module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Unconditional.ExtensionModel
public import GroundTheory.Brauer.BaseChangeRestriction
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section


/-!
# A finite field cutting out an open subgroup

For an imperfect field K, the fixed field in an algebraic closure may
contain an infinite purely inseparable extension. Work over the perfect
closure for Galois correspondence, then use compactness to select only
finitely many generators, together with the specified primitive root.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open IntermediateField
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem fixed_separates {H : Subgroup Γ} (hH : IsClosed (H : Set Γ)) {g : Γ} (hg : g ∉ H) :
    ∃ y : fixedField H, g y.val ≠ y.val := by
  let P := perfectClosure K Ω
  letI : IsGalois P Ω := IsGalois.mk
  let r : Gal(Ω/P) →* Γ := AlgEquiv.restrictScalarsHom K
  have onto : Function.Surjective r := by
    intro a
    have fg : a.toAlgHom.comp P.val = P.val := Subsingleton.elim _ _
    have fixed : ∀ x : P, a.toRingEquiv (algebraMap P Ω x) =
        algebraMap P Ω x := fun x => DFunLike.congr_fun fg x
    exact ⟨AlgEquiv.ofRingEquiv fixed,rfl⟩
  let J := H.comap r
  have hJ : IsClosed (J : Set Gal(Ω/P)) :=
    hH.preimage (GroundTheory.Brauer.continuous_restrictScalarsHom P)
  obtain ⟨g,rfl⟩ := onto g
  have hn : g ∉ (fixedField J).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField ⟨J,hJ⟩]
    exact hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨y,hy,hny⟩ := hn
  refine ⟨⟨y,(mem_fixedField_iff H y).mpr ?_⟩,hny⟩
  intro h hh
  obtain ⟨b,rfl⟩ := onto h
  exact (mem_fixedField_iff J y).mp hy b hh

theorem finite_cut (H : Subgroup Γ) (ho : IsOpen (H : Set Γ)) {z : Ω} (hz : ∀ g ∈ H, g z = z) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧ z ∈ E ∧ E.fixingSubgroup = H := by
  letI : CompactSpace Γ := ag_compact K
  let C (x : fixedField H) : Set Γ := {g | g x.val = x.val}
  have closed (x) : IsClosed (C x) := (gal_eval_lc K x.val).isClosed_fiber _
  have h : ((H : Set Γ)ᶜ ∩ ⋂ x, C x) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨y,hy⟩ := fixed_separates (H := H) (g := g) (H.isClosed_of_isOpen ho) hg.1
    exact hy (Set.mem_iInter.mp hg.2 y)
  obtain ⟨s,hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed C closed h
  let A := insert z (s.image (Subtype.val : fixedField H → Ω))
  let E := IntermediateField.adjoin K (A : Set Ω)
  letI : Finite (A : Set Ω) := A.finite_toSet.to_subtype
  have sub : E ≤ fixedField H := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h'
    · exact (mem_fixedField_iff H x).mpr hz
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h'
      exact y.property
  refine ⟨E,IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x),
    IntermediateField.subset_adjoin K _ (Finset.mem_insert_self _ _),?_⟩
  apply le_antisymm
  · intro g hg
    by_contra hn
    have ht : g ∈ ((H : Set Γ)ᶜ ∩ ⋂ x ∈ s, C x) := by
      refine ⟨hn,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
      exact (mem_fixingSubgroup_iff _ _).mp hg x.val
        (IntermediateField.subset_adjoin K _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ hx)))
    rw [hs] at ht
    exact ht
  · intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => (mem_fixedField_iff H x).mp (sub hx) g hg

variable {p : ℕ} [Fact p.Prime] {S : Finset (FinPrime K)}

theorem finite_field (c : Cross K p) (J : Subgroup ((places K).group S))
    (ho : IsOpen (J : Set ((places K).group S)))
    (hmu : ∀ g : Γ, (places K).proj S g ∈ J → ∀ z : Ω, z^p = 1 → g z = z) :
    ∃ E : IntermediateField K Ω, FiniteDimensional K E ∧
      (∃ z : E, IsPrimitiveRoot z p) ∧ E.fixingSubgroup = J.comap ((places K).proj S) := by
  letI : NeZero (p : K) := ⟨fun h => c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)⟩
  letI : NeZero (p : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero (algebraMap K Ω)).mpr (NeZero.ne (p : K))⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  obtain ⟨E,fE,hE,he⟩ := finite_cut (J.comap ((places K).proj S))
    (ho.preimage ((places K).quotient S).continuous) (fun g hg => hmu g hg z hz.pow_eq_one)
  refine ⟨E,fE,⟨⟨z,hE⟩,?_⟩,he⟩
  constructor
  · apply E.val.injective
    rw [map_pow,map_one]
    exact hz.pow_eq_one
  · intro n hn
    have h := congrArg E.val hn
    rw [map_pow,map_one] at h
    exact hz.dvd_of_pow_eq_one _ h

#print axioms finite_field
end GlobalProof.FF.Extension
end
