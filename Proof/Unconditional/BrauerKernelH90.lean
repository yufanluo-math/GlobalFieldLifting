module

public import Unconditional.BrauerInflateBoth
public import GlobalProof.CompactGalois
public import NewProof.MovingNumberHilbert
public import GroundTheory.Brauer.BaseChangeRestriction

@[expose] public section


/-! Hilbert 90 on an open subgroup, applied to the kernel of a
locally constant character. This handles infinite Galois extensions. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Temporary.PT NewProof.Moving.Number IntermediateField
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
local notation "G" => Gal(E/F)

theorem kernel_H90 {Q : Type} [Group Q] (ν : G →* Q) (lc : IsLocallyConstant ν) :
    HasH90 ν Eˣ := by
  let H : ClosedSubgroup G := ⟨ν.ker,lc.isClosed_fiber 1⟩
  let L := fixedField H.toSubgroup
  let r : Gal(E/L) →* G := AlgEquiv.restrictScalarsHom F
  have hr (σ : Gal(E/L)) : r σ ∈ ν.ker := by
    change r σ ∈ H.toSubgroup
    rw [← InfiniteGalois.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact σ.commutes (⟨z,hz⟩ : L)
  let j := r.codRestrict ν.ker hr
  have hj : Continuous j :=
    (GroundTheory.Brauer.continuous_restrictScalarsHom L).subtype_mk hr
  intro c hc he
  obtain ⟨b,hb⟩ := hilbert90 (c ∘ j) (hc.comp_continuous hj) (fun g h => by
    rw [Function.comp_apply,map_mul]; exact he (j g) (j h))
  refine ⟨b,?_⟩
  intro g
  have hg : g.val ∈ fixingSubgroup L := by
    unfold L
    rw [InfiniteGalois.fixingSubgroup_fixedField]
    exact g.property
  exact hb (fixingSubgroupEquiv L ⟨g.val,hg⟩)

theorem fixed_unit (x : Eˣ) (fix : ∀ g : G, g • x = x) :
    ∃ y : Fˣ, Units.map (algebraMap F E) y = x := by
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr
    (fun g => congrArg Units.val (fix g))
  have hn : y ≠ 0 := fun h => x.ne_zero (hy.symm.trans (by rw [h,map_zero]))
  exact ⟨Units.mk0 y hn,Units.ext hy⟩

theorem cyclic_galois {m : ℕ} [NeZero m] (ν : G →* Multiplicative (ZMod m))
    (lc : IsLocallyConstant ν) (onto : Function.Surjective ν)
    (z : G → G → Eˣ) (lz : IsLocallyConstant (Function.uncurry z)) (hz : Cocycle z)
    (b : G → Eˣ) (lb : IsLocallyConstant b)
    (hb : ∀ g h, ν g = 1 → ν h = 1 → z g h = factor b g h) :
    ∃ (x : Fˣ) (a : G → Eˣ), IsLocallyConstant a ∧
      ∀ g h, z g h = (Units.map (algebraMap F E) x : Eˣ) ^
        carry (ν g).toAdd (ν h).toAdd * factor a g h := by
  have act (x : Eˣ) : IsLocallyConstant (fun g : G => g • x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(gal_eval_lc F x.val).eventually_eq g] with t ht
    exact Units.ext ht
  obtain ⟨y,a,hfix,la,ha⟩ := cyclic_inflate ν lc onto (kernel_H90 ν lc) act z lz hz b lb hb
  obtain ⟨x,rfl⟩ := fixed_unit y hfix
  exact ⟨x,a,la,ha⟩

#print axioms cyclic_galois
end GlobalProof.FF.Brauer
end
