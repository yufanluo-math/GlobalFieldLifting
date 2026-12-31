module

public import ActualJordanShiftInBlocks
public import JordanFrobeniusDiscrepancyLift

@[expose] public section


noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped MatrixGroups BigOperators

variable {R k : Type*} [CommRing R] [Nontrivial R] [Field k]
variable {n : ℕ} (m : Fin n → ℕ)

private def reindexedSubstitution (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) : GL (Index m) R :=
  Units.map (Matrix.reindexAlgEquiv R R (jordanMonomialReindex m)).toMonoidHom
    (normalizedJordanBlockFamily R (repeatedJordanLength m) Q q₀ δ h)

private theorem reindexedSubstitution_det (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    GeneralLinearGroup.det (reindexedSubstitution m Q q₀ δ h) =
      ∏ b : RepeatedJordanBlocks m, δ ^ (repeatedJordanLength m b * (repeatedJordanLength m b - 1) / 2) := by
  rw [← normalizedJordanBlockFamily_det R (repeatedJordanLength m) Q q₀ δ h]
  apply Units.ext
  exact Matrix.det_reindex_self (jordanMonomialReindex m)
    (normalizedJordanBlockFamily R (repeatedJordanLength m) Q q₀ δ h).val

private theorem reindexedSubstitution_intertwines (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    (reindexedSubstitution m Q q₀ δ h).val * (1 + shiftMatrix (m := m) 1) =
      (1 + shiftMatrix (m := m) 1) ^ Q * (reindexedSubstitution m Q q₀ δ h).val := by
  let E := Matrix.reindexAlgEquiv R R (jordanMonomialReindex m)
  let S := normalizedJordanBlockFamily R (repeatedJordanLength m) Q q₀ δ h
  let U := unipotentJordanBlockFamily R (repeatedJordanLength m)
  rw [← unipotentJordanBlockFamily_reindex R m]
  change E S.val * E U = (E U) ^ Q * E S.val
  rw [← map_pow, ← map_mul, ← map_mul]
  exact congrArg E (normalizedJordanBlockFamily_intertwines R (repeatedJordanLength m) Q q₀ δ h)

/-- In a prescribed integral lift of a residual Jordan frame, the
unipotent arithmetic-size Frobenius relation lifts with the exact
determinant prescribed by the residue section. The normalization
hypothesis is `q₀² δ = Q`, where `δ` itself comes from that section. -/
theorem lift_Frobenius_in_Jordan_frame (f : R →+* k) (hf : Function.Surjective f)
    (hu : ∀ x, IsUnit (f x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x)
    (Q : ℕ) (q₀ δ : Rˣ) (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R))
    (hδ : θ (Units.map f.toMonoidHom δ) = δ)
    (X₀ : GL (Index m) k)
    (hX₀ : X₀.val * (1 + shiftMatrix (m := m) 1) =
      (1 + shiftMatrix (m := m) 1) ^ Q * X₀.val) :
    ∃ X : GL (Index m) R, GeneralLinearGroup.map f X = X₀ ∧
      X.val * (1 + shiftMatrix (m := m) 1) =
        (1 + shiftMatrix (m := m) 1) ^ Q * X.val ∧
      GeneralLinearGroup.det X = θ (GeneralLinearGroup.det X₀) := by
  have hQ : IsUnit (Q : k) := by
    rw [← map_natCast f Q, ← h]
    exact (q₀ ^ 2 * δ).isUnit.map f
  let S := reindexedSubstitution m Q q₀ δ h
  have hSdet : θ (GeneralLinearGroup.det (GeneralLinearGroup.map f S)) = GeneralLinearGroup.det S := by
    rw [GeneralLinearGroup.map_det, reindexedSubstitution_det, map_prod, map_prod]
    simp only [map_pow]
    apply Finset.prod_congr rfl
    intro b _
    exact congrArg (fun u : Rˣ => u ^ (repeatedJordanLength m b * (repeatedJordanLength m b - 1) / 2)) hδ
  exact lift_JordanFrobenius_discrepancy m f hf hu θ hθ Q n hQ
    (repeatedJordanShift_pow k m) S (reindexedSubstitution_intertwines m Q q₀ δ h) hSdet X₀ hX₀

#print axioms lift_Frobenius_in_Jordan_frame

end LiftingCharZero.TameJordan
