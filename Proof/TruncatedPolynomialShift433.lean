module

public import TruncatedPolynomialDerivative433
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Division by the polynomial variable on the residue-zero part of the
cubic quotient, landing in the literal square quotient. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Polynomial

variable (R : Type*) [CommRing R]

def squareConstant : R →+* Square R := (mkSquare R).comp Polynomial.C

def squareLinear (a b : R) : Square R :=
  squareConstant R a + squareConstant R b * mkSquare R Polynomial.X

theorem squareLinear_add (a b c d : R) :
    squareLinear R (a + c) (b + d) = squareLinear R a b + squareLinear R c d := by
  simp only [squareLinear, map_add]
  ring

theorem squareLinear_mul (a b c d : R) :
    squareLinear R a b * squareLinear R c d = squareLinear R (a * c) (a * d + b * c) := by
  simp only [squareLinear, map_add, map_mul]
  linear_combination
    (squareConstant R b * squareConstant R d) * square_mk_X_sq R

theorem reduceSquare_eq_squareLinear (x : Ring R) :
    reduceSquare R x = squareLinear R (coeff R 0 x) (coeff R 1 x) := by
  calc
    reduceSquare R x =
        reduceSquare R (ofCoefficients R (coeff R 0 x) (coeff R 1 x) (coeff R 2 x)) :=
      congrArg (reduceSquare R) (reconstruct R x).symm
    _ = _ := reduceSquare_ofCoefficients R _ _ _

def shiftDown : Ring R →+ Square R where
  toFun x := squareLinear R (coeff R 1 x) (coeff R 2 x)
  map_zero' := by simp [squareLinear]
  map_add' x y := by simp only [map_add, squareLinear_add]

@[simp] theorem shiftDown_ofCoefficients (a b c : R) :
    shiftDown R (ofCoefficients R a b c) = squareLinear R b c := by
  change squareLinear R (coeff R 1 _) (coeff R 2 _) = _
  rw [coeff_ofCoefficients_one, coeff_ofCoefficients_two]

theorem shiftDown_mul_right (a x : Ring R) (hx : coeff R 0 x = 0) :
    shiftDown R (a * x) = reduceSquare R a * shiftDown R x := by
  change squareLinear R (coeff R 1 (a * x)) (coeff R 2 (a * x)) =
    reduceSquare R a * squareLinear R (coeff R 1 x) (coeff R 2 x)
  rw [coeff_one_mul, coeff_two_mul, hx, mul_zero, mul_zero, add_zero, add_zero,
    reduceSquare_eq_squareLinear, squareLinear_mul]

theorem shiftDown_mul_left (x a : Ring R) (hx : coeff R 0 x = 0) :
    shiftDown R (x * a) = shiftDown R x * reduceSquare R a := by
  rw [mul_comm x a, shiftDown_mul_right R a x hx, mul_comm]

#print axioms shiftDown_ofCoefficients
#print axioms shiftDown_mul_right
#print axioms shiftDown_mul_left

end TruncatedPolynomialCube433
