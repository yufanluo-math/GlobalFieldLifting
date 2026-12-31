module

public import TruncatedMatrixShift433
public import TruncatedSquareScalarCoordinates433

@[expose] public section


/-! Coordinates of actual cubic matrices and their division to the
actual square matrix quotient. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1250000
set_option quotPrecheck false

variable (k ι : Type*) [Field k]

local notation "Mat" S:max => Matrix ι ι S
local notation "cubeC" => (mk k).comp Polynomial.C

def matrixOfCubicCoefficients433 (A B C : Mat k) : Mat (Ring k) :=
  Matrix.of fun i j => ofCoefficients k (A i j) (B i j) (C i j)

local notation "jet" => matrixOfCubicCoefficients433 k ι

theorem matrixOfCubicCoefficients_sub433 (A B C U V W : Mat k) :
    jet A B C - jet U V W = jet (A - U) (B - V) (C - W) := by
  apply Matrix.ext
  intro i j
  apply TruncatedPolynomialCube433.ext k
  intro n
  change coeff k n
      (ofCoefficients k (A i j) (B i j) (C i j) - ofCoefficients k (U i j) (V i j) (W i j)) =
    coeff k n (ofCoefficients k (A i j - U i j) (B i j - V i j) (C i j - W i j))
  fin_cases n
  · change coeff k 0 (_ - _) = coeff k 0 _
    simp only [map_sub, coeff_ofCoefficients_zero]
  · change coeff k 1 (_ - _) = coeff k 1 _
    simp only [map_sub, coeff_ofCoefficients_one]
  · change coeff k 2 (_ - _) = coeff k 2 _
    simp only [map_sub, coeff_ofCoefficients_two]

variable [Fintype ι] [DecidableEq ι]

theorem matrixOfCubicCoefficients_constant433 (A : Mat k) :
    jet A 0 0 = (cubeC).mapMatrix A := by
  apply Matrix.ext
  intro i j
  change ofCoefficients k (A i j) 0 0 = mk k (Polynomial.C (A i j))
  simp [ofCoefficients]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixShiftDown_ofCubicCoefficients433 (A B C : Mat k) :
    matrixShiftDown433 k ι (jet A B C) = matrixOfSquareCoefficients k ι B C := by
  apply Matrix.ext
  intro i j
  change shiftDown k (ofCoefficients k (A i j) (B i j) (C i j)) = squareOfCoefficients k (B i j) (C i j)
  rw [shiftDown_ofCoefficients]
  simp [squareLinear, squareOfCoefficients, squareConstant, RingHom.comp_apply, map_add, map_mul]

omit [DecidableEq ι] in
theorem matrixOfCubicCoefficients_mul433 (A B C U V W : Mat k) :
    jet A B C * jet U V W =
      jet (A * U) (A * V + B * U) (A * W + B * V + C * U) := by
  apply Matrix.ext
  intro i j
  apply TruncatedPolynomialCube433.ext k
  intro n
  change coeff k n ((jet A B C * jet U V W) i j) =
    coeff k n (ofCoefficients k ((A * U) i j) ((A * V + B * U) i j) ((A * W + B * V + C * U) i j))
  rw [Matrix.mul_apply, map_sum]
  fin_cases n
  · change (∑ l, coeff k 0 ((jet A B C) i l * (jet U V W) l j)) = coeff k 0 _
    simp only [matrixOfCubicCoefficients433, Matrix.of_apply, coeff_zero_mul,
      coeff_ofCoefficients_zero, Matrix.mul_apply]
  · change (∑ l, coeff k 1 ((jet A B C) i l * (jet U V W) l j)) = coeff k 1 _
    simp only [matrixOfCubicCoefficients433, Matrix.of_apply, coeff_one_mul, coeff_ofCoefficients_zero,
      coeff_ofCoefficients_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  · change (∑ l, coeff k 2 ((jet A B C) i l * (jet U V W) l j)) = coeff k 2 _
    simp only [matrixOfCubicCoefficients433, Matrix.of_apply, coeff_two_mul, coeff_ofCoefficients_zero,
      coeff_ofCoefficients_one, coeff_ofCoefficients_two, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_add_distrib]

theorem matrixOfCubicCoefficients_one433 : jet (1 : Mat k) 0 0 = 1 := by
  rw [matrixOfCubicCoefficients_constant433, map_one]

theorem cubicNormalizedInverse433 (g : GL ι (Ring k)) (X Y : Mat k) (hg : g.val = jet 1 X Y) :
    (g⁻¹).val = jet 1 (-X) (X * X - Y) := by
  let B := jet 1 (-X) (X * X - Y)
  have h1 : g.val * B = 1 := by
    rw [hg, matrixOfCubicCoefficients_mul433]
    simp only [mul_one, one_mul, mul_neg, neg_add_cancel]
    have hzero : X * X - Y + -(X * X) + Y = 0 := by abel
    rw [hzero, matrixOfCubicCoefficients_one433]
  calc
    (g⁻¹).val = (g⁻¹).val * 1 := by rw [mul_one]
    _ = (g⁻¹).val * (g.val * B) := by rw [h1]
    _ = B := by rw [← mul_assoc, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]

#print axioms matrixOfCubicCoefficients_sub433
#print axioms matrixOfCubicCoefficients_constant433
#print axioms matrixShiftDown_ofCubicCoefficients433
#print axioms matrixOfCubicCoefficients_mul433
#print axioms cubicNormalizedInverse433

end TruncatedPolynomialCube433
