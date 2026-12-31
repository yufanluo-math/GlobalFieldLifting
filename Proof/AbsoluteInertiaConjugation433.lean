module

public import RestrictedBufferedInflation

@[expose] public section


/-! The ramification generators use all prolongations, so they are
stable under conjugation in the actual absolute Galois group.

The pointwise transport argument is replayed from the attachment
audit's ActualGeometricValuationInertia in the common 4.33 model. -/

noncomputable section

namespace LiftingAudit

open IsLocalRing FunctionFieldRestrictedLocalization
open scoped Pointwise

variable (K : Type*) [Field K]
local notation "L" => SeparableClosure K
local notation "G" => Absolute K

private def valuationTransport (σ : G) (w : ValuationSubring L) : w ≃+* (σ • w : ValuationSubring L) where
  toFun x := ⟨σ x, ValuationSubring.smul_mem_pointwise_smul σ (x : L) w x.property⟩
  invFun x := ⟨σ.symm x, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.mp x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add σ (x : L) (y : L))

/-- Conjugation of inertia by an arithmetic automorphism is inertia at the
transported prolongation of the same base place. -/
theorem conj_mem_inertia (σ : G) (w : ValuationSubring L) (g : G)
    (hg : g ∈ inertia K w) :
    σ * g * σ⁻¹ ∈ inertia K (σ • w) := by
  obtain ⟨a, ha, rfl⟩ := hg
  let w' := σ • w
  have aFix : a.val • w = w := a.property
  let a' : w'.decompositionSubgroup K := ⟨σ * a.val * σ⁻¹, by
    change (σ * a.val * σ⁻¹) • (σ • w) = σ • w
    rw [mul_smul, inv_smul_smul, mul_smul, aFix]⟩
  refine ⟨a', ?_, rfl⟩
  change MulSemiringAction.toRingAut (w'.decompositionSubgroup K) (ResidueField w') a' = 1
  ext y
  obtain ⟨z', rfl⟩ := residue_surjective (R := w') y
  let e := valuationTransport K σ w
  obtain ⟨z, rfl⟩ := e.surjective z'
  change a' • residue w' (e z) = residue w' (e z)
  rw [← ResidueField.residue_smul]
  have moved : a' • (e z) = e (a • z) := by
    apply Subtype.ext
    change σ (a.val (σ.symm (σ z))) = σ (a.val z)
    rw [σ.symm_apply_apply]
  rw [moved]
  have eqRes : residue w (a • z) = residue w z := by
    rw [ResidueField.residue_smul]
    exact DFunLike.congr_fun ha (residue w z)
  let r := ResidueField.mapEquiv e
  change r (residue w (a • z)) = r (residue w z)
  exact congrArg r eqRes

/-- Conjugating a prolongation fixes its restriction to `K`. -/
theorem comap_smul (σ : G) (w : ValuationSubring L) :
    (σ • w).comap (algebraMap K L) = w.comap (algebraMap K L) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ.symm (algebraMap K L x) ∈ w ↔ _
  rw [σ.symm.commutes]

#print axioms conj_mem_inertia
#print axioms comap_smul

end LiftingAudit
