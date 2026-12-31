module

public import PrincipalProductPrecomplete
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section


/-! Enlarging the finite residue field produces a finite extension
of the actual Witt-vector coefficient ring. -/

noncomputable section

namespace LiftingAudit

open Submodule

variable (p : ℕ) [Fact p.Prime] {k l : Type*} [Field k] [Field l] [CharP k p] [CharP l p]
  [PerfectRing k p] [PerfectRing l p] (j : k →+* l)

local notation "W" => WittVector p k
local notation "W'" => WittVector p l
local notation "J" => (Ideal.span (Set.singleton (p : W)))
local notation "J'" => (Ideal.span (Set.singleton (p : W')))

theorem finiteWittResidueExtension [Finite l] :
    let : Algebra W W' := (WittVector.map j).toAlgebra
    Module.Finite W W' := by
  classical
  let : Fintype l := Fintype.ofFinite l
  let : Algebra W W' := (WittVector.map j).toAlgebra
  let f : (l → W) →ₗ[W] W' := Fintype.linearCombination W (WittVector.teichmuller p : l → W')
  have hW : IsAdicComplete J W := WittVector.isAdicCompleteIdealSpanP
  let : IsPrecomplete J W := hW.toIsPrecomplete
  let : IsPrecomplete J (l → W) := principalProduct_isPrecomplete (p : W)
  have hJ : (J).map (algebraMap W W') = J' := by
    change (Ideal.span ({(p : W)} : Set W)).map (algebraMap W W') = Ideal.span ({(p : W')} : Set W')
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hW' : IsAdicComplete J' W' := WittVector.isAdicCompleteIdealSpanP
  let : IsHausdorff J' W' := hW'.toIsHausdorff
  let : IsHausdorff J W' := IsHausdorff.of_map hJ.le
  refine Module.Finite.of_surjective f (surjective_of_mkQ_comp_surjective (I := J) ?_)
  intro x
  obtain ⟨y, rfl⟩ := (J • (⊤ : Submodule W W')).mkQ_surjective x
  refine ⟨Pi.single (WittVector.constantCoeff (p := p) y) 1, ?_⟩
  rw [LinearMap.comp_apply, show f (Pi.single (WittVector.constantCoeff (p := p) y) 1) =
      WittVector.teichmuller p (WittVector.constantCoeff (p := p) y) from by
    change Fintype.linearCombination W (WittVector.teichmuller p : l → W')
      (Pi.single (WittVector.constantCoeff (p := p) y) 1) = _
    rw [Fintype.linearCombination_apply_single, one_smul]]
  apply (Submodule.Quotient.eq _).mpr
  rw [Ideal.smul_top_eq_map, hJ]
  change WittVector.teichmuller p (WittVector.constantCoeff (p := p) y) - y ∈ Ideal.span ({(p : W')} : Set W')
  rw [← WittVector.ker_constantCoeff]
  change WittVector.constantCoeff (p := p) (WittVector.teichmuller p (WittVector.constantCoeff (p := p) y) - y) = 0
  simp only [map_sub, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]

#print axioms finiteWittResidueExtension

end LiftingAudit
