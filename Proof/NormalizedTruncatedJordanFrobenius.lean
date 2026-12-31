module

public import TruncatedJordanFrobeniusMatrix
public import ConstituentDeterminantNormalization

@[expose] public section


noncomputable section
set_option maxHeartbeats 3400000

namespace LiftingCharZero.TameJordan

open Matrix LiftingCharZero.CHT
open scoped MatrixGroups BigOperators

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The precise common scalar normalization of a length-`n` tame
Frobenius block. One supplies units `q₀,δ` whose relation is `q₀² δ = Q`.
For the odd coefficient prime one takes `δ` to be the Teichmüller norm,
and for the dyadic case one takes `δ=1`. -/
def normalizedFrobeniusSubstitution (n Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) : GL (Fin n) R :=
  constituentScalar ((q₀⁻¹) ^ (n - 1)) * frobeniusSubstitutionGL R n Q
    (by rw [← h]; exact (q₀ ^ 2 * δ).isUnit)

/-- This normalization retains precisely the desired scalar lift of the
norm, raised to the monomial determinant exponent. -/
theorem normalizedFrobeniusSubstitution_det (n Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    Matrix.GeneralLinearGroup.det (normalizedFrobeniusSubstitution R n Q q₀ δ h) =
      δ ^ (n * (n - 1) / 2) := by
  let m := n * (n - 1) / 2
  have hnum : (n - 1) * n = 2 * m := by
    rw [Nat.mul_comm (n - 1), Nat.mul_comm 2 m, show m = n * (n - 1) / 2 from rfl,
      ← Finset.sum_range_id, Finset.sum_range_id_mul_two]
  let u := frobeniusSubstitutionGL R n Q (by rw [← h]; exact (q₀ ^ 2 * δ).isUnit)
  have hdet : Matrix.GeneralLinearGroup.det u = (q₀ ^ 2 * δ) ^ m := by
    apply Units.ext
    change (frobeniusSubstitutionMatrix R n Q).det = (((q₀ ^ 2 * δ) ^ m : Rˣ) : R)
    rw [frobeniusSubstitutionMatrix_det, Units.val_pow_eq_pow_val, h]
  change Matrix.GeneralLinearGroup.det (constituentScalar ((q₀⁻¹) ^ (n - 1)) * u) = _
  rw [map_mul, constituentScalar_det, Fintype.card_fin, ← pow_mul, hnum, hdet, mul_pow, ← pow_mul]
  change (q₀⁻¹) ^ (2 * m) * (q₀ ^ (2 * m) * δ ^ m) = δ ^ m
  rw [inv_pow, inv_mul_cancel_left]

/-- The exact tame intertwiner identity continues to hold after
normalization in the coefficient ring. -/
theorem normalizedFrobeniusSubstitution_intertwines (n Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    (normalizedFrobeniusSubstitution R n Q q₀ δ h).val * truncatedUnipotentMatrix R n =
      truncatedUnipotentMatrix R n ^ Q * (normalizedFrobeniusSubstitution R n Q q₀ δ h).val := by
  let c := (((q₀⁻¹) ^ (n - 1) : Rˣ) : R)
  have hc : (constituentScalar (I := Fin n) ((q₀⁻¹) ^ (n - 1))).val =
      c • (1 : Matrix (Fin n) (Fin n) R) := (Matrix.smul_one_eq_diagonal c).symm
  change ((constituentScalar ((q₀⁻¹) ^ (n - 1))).val * frobeniusSubstitutionMatrix R n Q) *
      truncatedUnipotentMatrix R n =
    truncatedUnipotentMatrix R n ^ Q *
      ((constituentScalar ((q₀⁻¹) ^ (n - 1))).val * frobeniusSubstitutionMatrix R n Q)
  rw [hc, Matrix.smul_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul,
    frobeniusSubstitutionMatrix_intertwines]

#print axioms normalizedFrobeniusSubstitution_det
#print axioms normalizedFrobeniusSubstitution_intertwines

end LiftingCharZero.TameJordan
