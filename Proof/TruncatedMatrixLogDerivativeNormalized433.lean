module

public import TruncatedMatrixLogDerivative433
public import TruncatedPolynomialShift433

@[expose] public section


/-! The normalized original matrix (1+tX+t^2Y) has logarithmic
derivative (X+t(2Y-X^2)) in the actual square quotient. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Polynomial Matrix

set_option Elab.async false
set_option maxHeartbeats 1350000

variable (R ι : Type*) [CommRing R]

variable [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι R
local notation "Mat₂" => Matrix ι ι (Square R)
local notation "c₂" => squareConstant R
local notation "t₂" => mkSquare R (Polynomial.X : Polynomial R)

omit [DecidableEq ι] in
private theorem squareParameter_smul_mul_smul_zero (U V : Mat₂) :
    (t₂ • U) * (t₂ • V) = 0 := by
  ext i j
  change (∑ l, (t₂ * U i l) * (t₂ * V l j)) = 0
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [mul_mul_mul_comm, ← pow_two, square_mk_X_sq, zero_mul]

theorem matrixLogDerivativeSquare_normalized (A : GL ι (Ring R)) (X Y : Mat)
    (hA : ∀ i j, A.val i j = ofCoefficients R ((1 : Mat) i j) (X i j) (Y i j)) :
    matrixLogDerivativeSquare R ι A =
      (c₂).mapMatrix X + t₂ • (c₂).mapMatrix ((2 : R) • Y - X ^ 2) := by
  let g := linearGroupReduceSquare R ι A
  let U : Mat₂ := (c₂).mapMatrix X
  let V : Mat₂ := (c₂).mapMatrix ((2 : R) • Y)
  have hRed : g.val = 1 + t₂ • U := by
    ext i j
    change reduceSquare R (A.val i j) = (1 : Mat₂) i j + (t₂ • U) i j
    rw [hA, reduceSquare_ofCoefficients, Matrix.smul_apply, smul_eq_mul]
    have hOne : c₂ ((1 : Mat) i j) = (1 : Mat₂) i j :=
      congrArg (fun B : Mat₂ => B i j) (map_one ((c₂).mapMatrix : Mat →+* Mat₂))
    change c₂ ((1 : Mat) i j) + c₂ (X i j) * t₂ = (1 : Mat₂) i j + t₂ * c₂ (X i j)
    rw [hOne, mul_comm (c₂ (X i j)) t₂]
  have hDeriv : matrixDerivativeSquare R ι A.val = U + t₂ • V := by
    ext i j
    change derivativeSquare R (A.val i j) = U i j + (t₂ • V) i j
    rw [hA, derivativeSquare_ofCoefficients, map_add, map_mul, Matrix.smul_apply, smul_eq_mul]
    change c₂ (X i j) + c₂ ((2 : R) * Y i j) * t₂ = c₂ (X i j) + t₂ * c₂ ((2 : R) * Y i j)
    rw [mul_comm (c₂ ((2 : R) * Y i j)) t₂]
  let Z : Mat₂ := t₂ • U
  have hRight : g.val * (1 - Z) = 1 := by
    rw [hRed]
    change (1 + Z) * (1 - Z) = 1
    have hZ : Z * Z = 0 := squareParameter_smul_mul_smul_zero R ι U U
    rw [add_mul, one_mul, mul_sub, mul_one, hZ, sub_zero, sub_add_cancel]
  have hInv : (g⁻¹).val = 1 - Z := by
    calc
      _ = (g⁻¹).val * 1 := by rw [mul_one]
      _ = (g⁻¹).val * (g.val * (1 - Z)) := by rw [hRight]
      _ = _ := by rw [← mul_assoc, show (g⁻¹).val * g.val = 1 from g.inv_val, one_mul]
  change matrixDerivativeSquare R ι A.val * (g⁻¹).val = _
  rw [hDeriv, hInv]
  change (U + t₂ • V) * (1 - t₂ • U) = U + t₂ • (c₂).mapMatrix ((2 : R) • Y - X ^ 2)
  have hExpand : (U + t₂ • V) * (1 - t₂ • U) =
      U + t₂ • V - (U * (t₂ • U) + (t₂ • V) * (t₂ • U)) := by
    rw [mul_sub, mul_one, add_mul]
  have hMulSmul : U * (t₂ • U) = t₂ • (U * U) := Matrix.mul_smul U t₂ U
  have hSmulSub : t₂ • V - t₂ • (U * U) = t₂ • (V - U * U) := (smul_sub t₂ V (U * U)).symm
  rw [hExpand, squareParameter_smul_mul_smul_zero R ι V U, add_zero, hMulSmul, add_sub_assoc,
    hSmulSub, map_sub, map_pow, pow_two]

#print axioms matrixLogDerivativeSquare_normalized

end TruncatedPolynomialCube433
