module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GroundTheory.ProfiniteCohomology.ProcyclicDefs
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section


noncomputable section

open GroundTheory.ProfCoh Filter
open scoped Topology

namespace LiftingAudit.NativeProcyclicSection

private def cyclicMap {G : Type*} [Group G] (a : G) (n : ℕ)
    (hn : a ^ n = 1) : Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n
    ⟨zmultiplesHom (Additive G) (Additive.ofMul a), by
      change Additive.ofMul (a ^ (n : ℤ)) = Additive.ofMul (1 : G)
      rw [zpow_natCast, hn]⟩)

private theorem cyclicMap_generator {G : Type*} [Group G] (a : G) (n : ℕ)
    (hn : a ^ n = 1) : cyclicMap a n hn (Multiplicative.ofAdd 1) = a := by
  unfold cyclicMap
  simp only [AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply]
  have h : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod n)) =
      ((1 : ℤ) : ZMod n) := by simp
  rw [h, ZMod.lift_coe]
  change a ^ (1 : ℤ) = a
  rw [zpow_one]

private theorem continuous_of_open_ker {C Q : Type*}
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [IsTopologicalGroup Q]
    (f : C →* Q) (hk : IsOpen (f.ker : Set C)) : Continuous f := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one] at hU
  refine mem_of_superset (hk.mem_nhds f.ker.one_mem) fun a ha => ?_
  change f a ∈ U
  rw [MonoidHom.mem_ker.mp ha]
  exact mem_of_mem_nhds hU

/-- A profinite homomorphism to a group with a profinite-integer
    generator splits through any chosen lift of that generator. Its
    inverse on the closure of the cyclic subgroup supplies the
    section. -/
theorem exists_section {G C : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [T2Space C]
    (π : G →* C) (hπ : Continuous π) (c : C) (hc : IsZHatGenerator c)
    (a : G) (ha : π a = c) :
    ∃ s : C →* G, Continuous s ∧ s c = a ∧ ∀ x, π (s x) = x := by
  let H := (Subgroup.zpowers a).topologicalClosure
  let p := π.comp H.subtype
  let : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  have hp : Continuous p := hπ.comp continuous_subtype_val
  have hsurj : Function.Surjective p := by
    have hclosed := (isCompact_range hp).isClosed
    have hsub : (Subgroup.zpowers c : Set C) ⊆ Set.range p := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨a^n, Subgroup.le_topologicalClosure _ ⟨n, rfl⟩⟩, ?_⟩
      change π (a^n) = c^n
      rw [map_zpow, ha]
    exact fun x => closure_minimal hsub hclosed (hc.dense x)
  have hinj : Function.Injective p := by
    apply (MonoidHom.ker_eq_bot_iff p).mp
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : π x.val = 1 := MonoidHom.mem_ker.mp hx
    change x = 1
    apply Subtype.ext
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := G) (U := ({x.val} : Set G)ᶜ) isOpen_compl_singleton
      (Set.mem_compl_singleton_iff.mpr (fun h => hne h.symm))
    let Q := G ⧸ N.toSubgroup
    let proj := QuotientGroup.mk' N.toSubgroup
    let : Finite Q := N.toSubgroup.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
    let : DiscreteTopology Q := by
      rw [discreteTopology_iff_isOpen_singleton_one]
      apply (QuotientGroup.isQuotientMap_mk N.toSubgroup).isOpen_preimage.mp
      change IsOpen ((QuotientGroup.mk : G → Q) ⁻¹' {1})
      convert N.toOpenSubgroup.isOpen using 1
      ext y
      exact QuotientGroup.eq_one_iff y
    let n := orderOf (proj a)
    obtain ⟨q, hq, hg⟩ := hc.exists_hom n (orderOf_pos (proj a))
    let : TopologicalSpace (Multiplicative (ZMod n)) := ⊥
    let : DiscreteTopology (Multiplicative (ZMod n)) := ⟨rfl⟩
    let r := cyclicMap (proj a) n (pow_orderOf_eq_one (proj a))
    let f := r.comp (q.comp π)
    have hr : Continuous r := continuous_of_discreteTopology
    have hf : Continuous f :=
      hr.comp ((continuous_of_open_ker q hq).comp hπ)
    have hgen : f a = proj a := by
      change cyclicMap (proj a) n (pow_orderOf_eq_one (proj a)) (q (π a)) = proj a
      rw [ha, hg, cyclicMap_generator]
    have hmatch : (H : Set G) ⊆ {y | f y = proj y} := by
      apply closure_minimal _ (isClosed_eq hf QuotientGroup.continuous_mk)
      rintro _ ⟨j, rfl⟩
      change f (a^j) = proj (a^j)
      rw [map_zpow, map_zpow, hgen]
    have hfx := hmatch x.property
    change cyclicMap (proj a) n (pow_orderOf_eq_one (proj a)) (q (π x.val)) = proj x.val at hfx
    rw [hx', map_one, map_one] at hfx
    exact hN ((QuotientGroup.eq_one_iff x.val).mp hfx.symm) rfl
  let e : H ≃* C := MulEquiv.ofBijective p ⟨hinj, hsurj⟩
  let E := hp.homeoOfEquivCompactToT2 (f := e.toEquiv)
  let s := H.subtype.comp e.symm.toMonoidHom
  refine ⟨s, continuous_subtype_val.comp E.symm.continuous, ?_, fun x => e.apply_symm_apply x⟩
  let aH : H := ⟨a, Subgroup.le_topologicalClosure _ ⟨1, by simp⟩⟩
  have haH : e aH = c := ha
  change ((e.symm c : H) : G) = a
  rw [← haH, e.symm_apply_apply]

#print axioms exists_section

end LiftingAudit.NativeProcyclicSection
