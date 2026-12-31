module

public import TruncatedPolynomialCube433
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section


/-! The literal polynomial derivative from the cubic quotient to the
square quotient, with its product rule over the actual reduction. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Polynomial

set_option Elab.async false
set_option maxHeartbeats 800000

variable (R : Type*) [CommRing R]

def squareIdeal : Ideal (Polynomial R) := Ideal.span {((Polynomial.X : Polynomial R) ^ 2)}

abbrev Square := Polynomial R ⧸ squareIdeal R

def mkSquare : Polynomial R →+* Square R := Ideal.Quotient.mk (squareIdeal R)

theorem cube_le_square : cubeIdeal R ≤ squareIdeal R := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain rfl := Set.mem_singleton_iff.mp hf
  exact Ideal.mem_span_singleton.mpr ⟨Polynomial.X, pow_succ _ 2⟩

def reduceSquare : Ring R →+* Square R := Ideal.Quotient.factor (cube_le_square R)

@[simp] theorem reduceSquare_mk (f : Polynomial R) : reduceSquare R (mk R f) = mkSquare R f := rfl

private theorem derivative_mem_square (f : Polynomial R) (hf : f ∈ cubeIdeal R) :
    derivative f ∈ squareIdeal R := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
  have h₂ : (Polynomial.X : Polynomial R) ^ 2 ∈ squareIdeal R :=
    Ideal.subset_span (Set.mem_singleton _)
  have h₃ : (Polynomial.X : Polynomial R) ^ 3 ∈ squareIdeal R :=
    cube_le_square R (Ideal.subset_span (Set.mem_singleton _))
  rw [derivative_mul, derivative_X_pow]
  exact (squareIdeal R).add_mem
    ((squareIdeal R).mul_mem_right g ((squareIdeal R).mul_mem_left _ h₂))
    ((squareIdeal R).mul_mem_right _ h₃)

def derivativeSquare : Ring R →+ Square R :=
  QuotientAddGroup.lift (cubeIdeal R).toAddSubgroup
    ((mkSquare R).toAddMonoidHom.comp (derivative : Polynomial R →ₗ[R] Polynomial R).toAddMonoidHom)
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (derivative_mem_square R f hf))

@[simp] theorem derivativeSquare_mk (f : Polynomial R) :
    derivativeSquare R (mk R f) = mkSquare R (derivative f) := rfl

@[simp] theorem derivativeSquare_one : derivativeSquare R 1 = 0 := by
  change mkSquare R (derivative (1 : Polynomial R)) = 0
  rw [derivative_one, map_zero]

theorem derivativeSquare_mul (x y : Ring R) :
    derivativeSquare R (x * y) =
      derivativeSquare R x * reduceSquare R y + reduceSquare R x * derivativeSquare R y := by
  induction x using Quotient.inductionOn' with
  | _ f =>
    induction y using Quotient.inductionOn' with
    | _ g =>
      change mkSquare R (derivative (f * g)) =
        mkSquare R (derivative f) * mkSquare R g + mkSquare R f * mkSquare R (derivative g)
      rw [derivative_mul, map_add, map_mul, map_mul]

theorem derivativeSquare_ofCoefficients (a b c : R) :
    derivativeSquare R (ofCoefficients R a b c) =
      mkSquare R (C b + C (2 * c) * Polynomial.X) := by
  rw [ofCoefficients, derivativeSquare_mk]
  congr 1
  simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    derivative_X, mul_one, derivative_X_pow, Nat.cast_ofNat]
  rw [show 2 - 1 = (1 : ℕ) by decide, pow_one, ← mul_assoc, ← Polynomial.C_mul,
    mul_comm c 2]

@[simp] theorem square_mk_X_sq : mkSquare R (Polynomial.X : Polynomial R) ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

@[simp] theorem reduceSquare_ofCoefficients (a b c : R) :
    reduceSquare R (ofCoefficients R a b c) =
      mkSquare R (C a) + mkSquare R (C b) * mkSquare R Polynomial.X := by
  simp only [ofCoefficients, reduceSquare_mk, map_add, map_mul, map_pow, square_mk_X_sq,
    mul_zero, add_zero]

#print axioms reduceSquare_mk
#print axioms derivativeSquare_mk
#print axioms derivativeSquare_mul
#print axioms derivativeSquare_ofCoefficients
#print axioms square_mk_X_sq
#print axioms reduceSquare_ofCoefficients

end TruncatedPolynomialCube433
