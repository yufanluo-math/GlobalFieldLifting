module

public import TruncatedPolynomialDerivative433
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


/-! The entrywise derivative on the actual cubic matrix quotient and
the resulting right logarithmic derivative on its general linear group. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1000000

variable (R ι : Type*) [CommRing R]

abbrev matrixDerivativeSquare : Matrix ι ι (Ring R) →+ Matrix ι ι (Square R) :=
  (derivativeSquare R).mapMatrix

variable [Fintype ι] [DecidableEq ι]

theorem matrixDerivativeSquare_mul (A B : Matrix ι ι (Ring R)) :
    matrixDerivativeSquare R ι (A * B) =
      matrixDerivativeSquare R ι A * (reduceSquare R).mapMatrix B +
        (reduceSquare R).mapMatrix A * matrixDerivativeSquare R ι B := by
  ext i j
  change derivativeSquare R (∑ l, A i l * B l j) =
    (∑ l, derivativeSquare R (A i l) * reduceSquare R (B l j)) +
      (∑ l, reduceSquare R (A i l) * derivativeSquare R (B l j))
  rw [map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun l _ => derivativeSquare_mul R (A i l) (B l j))

abbrev linearGroupReduceSquare : GL ι (Ring R) →* GL ι (Square R) :=
  GeneralLinearGroup.map (reduceSquare R)

def matrixLogDerivativeSquare (A : GL ι (Ring R)) : Matrix ι ι (Square R) :=
  matrixDerivativeSquare R ι A.val * ((linearGroupReduceSquare R ι A)⁻¹).val

theorem matrixLogDerivativeSquare_mul (A B : GL ι (Ring R)) :
    matrixLogDerivativeSquare R ι (A * B) = matrixLogDerivativeSquare R ι A +
      (linearGroupReduceSquare R ι A).val * matrixLogDerivativeSquare R ι B *
        ((linearGroupReduceSquare R ι A)⁻¹).val := by
  let a := linearGroupReduceSquare R ι A
  let b := linearGroupReduceSquare R ι B
  let dA := matrixDerivativeSquare R ι A.val
  let dB := matrixDerivativeSquare R ι B.val
  unfold matrixLogDerivativeSquare
  change matrixDerivativeSquare R ι (A.val * B.val) *
      ((linearGroupReduceSquare R ι (A * B))⁻¹).val =
    dA * (a⁻¹).val + a.val * (dB * (b⁻¹).val) * (a⁻¹).val
  rw [matrixDerivativeSquare_mul, map_mul, _root_.mul_inv_rev]
  change (dA * b.val + a.val * dB) * ((b⁻¹).val * (a⁻¹).val) =
    dA * (a⁻¹).val + a.val * (dB * (b⁻¹).val) * (a⁻¹).val
  rw [add_mul]
  apply congrArg₂ (· + ·)
  · calc
      _ = dA * (b.val * (b⁻¹).val) * (a⁻¹).val := by simp only [mul_assoc]
      _ = _ := by rw [show b.val * (b⁻¹).val = 1 from b.val_inv, mul_one]
  · simp only [mul_assoc]

/-- The logarithmic derivative pulled back by the given cubic representation
satisfies the cocycle identity for conjugation by the original square reduction. -/
theorem matrixLogDerivativeSquare_comp_cocycle {G : Type*} [Group G]
    (ρ : G →* GL ι (Ring R)) (g h : G) :
    matrixLogDerivativeSquare R ι (ρ (g * h)) = matrixLogDerivativeSquare R ι (ρ g) +
      (linearGroupReduceSquare R ι (ρ g)).val * matrixLogDerivativeSquare R ι (ρ h) *
        ((linearGroupReduceSquare R ι (ρ g))⁻¹).val := by
  rw [map_mul, matrixLogDerivativeSquare_mul]

#print axioms matrixDerivativeSquare_mul
#print axioms matrixLogDerivativeSquare_mul
#print axioms matrixLogDerivativeSquare_comp_cocycle

end TruncatedPolynomialCube433
