module

public import TruncatedSquareScalarCoordinates433

@[expose] public section


/-! Read actual conjugation modulo t² in the original two coordinates.
The first-order shear includes the full first coefficient c. -/

noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix Polynomial

set_option Elab.async false
set_option maxHeartbeats 1000000

variable (k I : Type*) [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Mat₂" => Matrix I I (Square k)
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "jet" => matrixOfSquareCoefficients k I
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

omit [DecidableEq I] in
theorem squareMatrixCoeff_zero_mul (A B : Mat₂) :
    coeff₀ (A * B) = coeff₀ A * coeff₀ B := by
  ext i j
  change squareCoeff k 0 (∑ l, A i l * B l j) = ∑ l, squareCoeff k 0 (A i l) * squareCoeff k 0 (B l j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun l _ => squareCoeff_zero_mul k (A i l) (B l j))

omit [DecidableEq I] in
theorem squareMatrixCoeff_one_mul (A B : Mat₂) :
    coeff₁ (A * B) = coeff₀ A * coeff₁ B + coeff₁ A * coeff₀ B := by
  ext i j
  change squareCoeff k 1 (∑ l, A i l * B l j) =
    (∑ l, squareCoeff k 0 (A i l) * squareCoeff k 1 (B l j)) +
      (∑ l, squareCoeff k 1 (A i l) * squareCoeff k 0 (B l j))
  rw [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l _ => squareCoeff_one_mul k (A i l) (B l j))

omit [DecidableEq I] in
theorem matrixOfSquareCoefficients_mul (A B C D : Mat) :
    jet A B * jet C D = jet (A * C) (A * D + B * C) := by
  apply squareMatrixCoefficients_ext k I
  · simp only [squareMatrixCoeff_zero_mul, mapSquareCoeff_zero_matrixOf]
  · simp only [squareMatrixCoeff_one_mul, mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf]

omit [Fintype I] in
theorem matrixOfSquareCoefficients_one : jet (1 : Mat) 0 = 1 := by
  ext i j
  change squareOfCoefficients k ((1 : Mat) i j) 0 = (1 : Mat₂) i j
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp [squareOfCoefficients]

private theorem squareAdjoint_originalJet_inverse (g : GL I (Square k)) (s : GL I k) (c : Mat)
    (hg : g.val = jet s.val (c * s.val)) :
    (g⁻¹).val = jet (s⁻¹).val (-((s⁻¹).val * c)) := by
  let v := jet (s⁻¹).val (-((s⁻¹).val * c))
  have hUnit : s.val * (s⁻¹).val = 1 := s.val_inv
  have h₁ : s.val * ((s⁻¹).val * c) = c := by rw [← mul_assoc, hUnit, one_mul]
  have h₂ : (c * s.val) * (s⁻¹).val = c := by rw [mul_assoc, hUnit, mul_one]
  have hRight : g.val * v = 1 := by
    change g.val * jet (s⁻¹).val (-((s⁻¹).val * c)) = 1
    rw [hg, matrixOfSquareCoefficients_mul, hUnit, mul_neg, h₁, h₂, neg_add_cancel,
      matrixOfSquareCoefficients_one]
  calc
    (g⁻¹).val = (g⁻¹).val * 1 := by rw [mul_one]
    _ = (g⁻¹).val * (g.val * v) := by rw [hRight]
    _ = v := by rw [← mul_assoc, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]

theorem squareScalarAdjoint_originalJet (g : GL I (Square k)) (s : GL I k) (c A B : Mat)
    (hg : g.val = jet s.val (c * s.val)) :
    squareScalarCoordinateEquiv k I
      (squareScalarAdjointAction k I g (squareMatrixModScalarsMk k I (jet A B))) =
        (q (s.val * A * (s⁻¹).val),
          q ((s.val * B * (s⁻¹).val) + (c * (s.val * A * (s⁻¹).val) -
            (s.val * A * (s⁻¹).val) * c))) := by
  change squareScalarCoordinateEquiv k I
    (squareScalarAdjoint k I g (squareMatrixModScalarsMk k I (jet A B))) = _
  rw [squareScalarAdjoint_mk, hg, squareAdjoint_originalJet_inverse k I g s c hg,
    matrixOfSquareCoefficients_mul, matrixOfSquareCoefficients_mul, squareScalarCoordinateEquiv_matrixOf]
  have hBottom : (s.val * A) * (-((s⁻¹).val * c)) + (s.val * B + (c * s.val) * A) * (s⁻¹).val =
      (s.val * B * (s⁻¹).val) +
        (c * (s.val * A * (s⁻¹).val) - (s.val * A * (s⁻¹).val) * c) := by
    rw [mul_neg, add_mul, neg_add_eq_sub, add_sub_assoc]
    simp only [mul_assoc]
  rw [hBottom]

#print axioms squareMatrixCoeff_zero_mul
#print axioms squareMatrixCoeff_one_mul
#print axioms squareScalarAdjoint_originalJet

end TruncatedPolynomialCube433
