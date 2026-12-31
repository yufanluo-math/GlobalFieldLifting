module

public import TruncatedPolynomialShift433
public import TruncatedMatrixLogDerivative433

@[expose] public section


/-! Matrix division by the parameter in the actual cubic quotient.
Scalar constant terms can be removed before computing conjugation. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1350000
set_option quotPrecheck false

variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" S:max => Matrix ι ι S
local notation "c₀" => (constantCoeff R).mapMatrix
local notation "red" => (reduceSquare R).mapMatrix
local notation "cubeC" => (mk R).comp Polynomial.C
local notation "sqC" => squareConstant R

def matrixShiftDown433 : Mat (Ring R) →+ Mat (Square R) :=
  (shiftDown R).mapMatrix

local notation "shift" => matrixShiftDown433 R ι

theorem matrixShiftDown_mul_left433 (A B : Mat (Ring R)) (hB : c₀ B = 0) :
    shift (A * B) = red A * shift B := by
  ext i j
  change shiftDown R (∑ l, A i l * B l j) =
    ∑ l, reduceSquare R (A i l) * shiftDown R (B l j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun l _ => shiftDown_mul_right R (A i l) (B l j)
    (congrArg (fun M : Mat R => M l j) hB))

theorem matrixShiftDown_mul_right433 (A B : Mat (Ring R)) (hA : c₀ A = 0) :
    shift (A * B) = shift A * red B := by
  ext i j
  change shiftDown R (∑ l, A i l * B l j) =
    ∑ l, shiftDown R (A i l) * reduceSquare R (B l j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun l _ => shiftDown_mul_left R (A i l) (B l j)
    (congrArg (fun M : Mat R => M i l) hA))

theorem matrixShiftDown_scalar_constant433 (a : R) :
    shift (Matrix.scalar ι (cubeC a)) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    change shiftDown R ((Matrix.scalar ι (cubeC a)) i i) = 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    change squareLinear R ((Polynomial.C a).coeff 1) ((Polynomial.C a).coeff 2) = 0
    simp [squareLinear]
  · change shiftDown R ((Matrix.scalar ι (cubeC a)) i j) = 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h, map_zero]

theorem matrixShiftDown_adjoint433 (g : GL ι (Ring R)) (B : Mat (Ring R)) (b : R)
    (hB : c₀ B = Matrix.scalar ι b) :
    shift (g.val * B * (g⁻¹).val) = red g.val * shift B * red (g⁻¹).val := by
  let C : Mat (Ring R) := Matrix.scalar ι (cubeC b)
  let E : Mat (Ring R) := B - C
  have hC : c₀ C = Matrix.scalar ι b := by
    ext i j
    by_cases h : i = j
    · subst j
      change constantCoeff R ((Matrix.scalar ι (cubeC b)) i i) = (Matrix.scalar ι b) i i
      rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      change (Polynomial.C b).coeff 0 = b
      simp
    · change constantCoeff R ((Matrix.scalar ι (cubeC b)) i j) = (Matrix.scalar ι b) i j
      rw [Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ h, map_zero]
  have hE : c₀ E = 0 := by
    change c₀ (B - C) = 0
    rw [map_sub, hB, hC, sub_self]
  have hgE : c₀ (g.val * E) = 0 := by rw [map_mul, hE, mul_zero]
  have hConjC : g.val * C * (g⁻¹).val = C := by
    change g.val * Matrix.scalar ι (cubeC b) * (g⁻¹).val = _
    rw [← Matrix.scalar_comm (cubeC b) (Commute.all _) g.val, mul_assoc,
      show g.val * (g⁻¹).val = 1 from g.val_inv, mul_one]
  have hSum : B = E + C := (sub_add_cancel B C).symm
  have hShiftC : shift C = 0 := matrixShiftDown_scalar_constant433 R ι b
  rw [hSum, mul_add, add_mul, hConjC, map_add, hShiftC, add_zero,
    matrixShiftDown_mul_right433 R ι _ _ hgE, matrixShiftDown_mul_left433 R ι _ _ hE,
    map_add, hShiftC, add_zero]

#print axioms matrixShiftDown_mul_left433
#print axioms matrixShiftDown_mul_right433
#print axioms matrixShiftDown_scalar_constant433
#print axioms matrixShiftDown_adjoint433

end TruncatedPolynomialCube433
