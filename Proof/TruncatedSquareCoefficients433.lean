module

public import TruncatedPolynomialDerivative433

@[expose] public section


/-! The two actual coefficients of the square quotient and their
convolution, used to compare its conjugation action with the two jets. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Polynomial

set_option Elab.async false

variable (R : Type*) [CommRing R]

def squareCoeff (n : Fin 2) : Square R →+ R :=
  QuotientAddGroup.lift (squareIdeal R).toAddSubgroup
    (Polynomial.lcoeff R n).toAddMonoidHom (by
      intro f hf
      have hd : (Polynomial.X : Polynomial R) ^ 2 ∣ f := Ideal.mem_span_singleton.mp hf
      exact Polynomial.X_pow_dvd_iff.mp hd n n.isLt)

@[simp] theorem squareCoeff_mk (n : Fin 2) (f : Polynomial R) :
    squareCoeff R n (mkSquare R f) = f.coeff n := rfl

theorem square_ext {x y : Square R} (h : ∀ n : Fin 2, squareCoeff R n x = squareCoeff R n y) :
    x = y := by
  induction x using Quotient.inductionOn' with
  | _ f =>
    induction y using Quotient.inductionOn' with
    | _ g =>
      change mkSquare R f = mkSquare R g
      rw [mkSquare, Ideal.Quotient.eq]
      change f - g ∈ Ideal.span {((Polynomial.X : Polynomial R) ^ 2)}
      rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro n hn
      have hₙ := h ⟨n, hn⟩
      change f.coeff n = g.coeff n at hₙ
      rw [Polynomial.coeff_sub, hₙ, sub_self]

def squareOfCoefficients (a b : R) : Square R := mkSquare R (C a + C b * X)

@[simp] theorem squareCoeff_ofCoefficients_zero (a b : R) :
    squareCoeff R 0 (squareOfCoefficients R a b) = a := by
  change (C a + C b * X).coeff 0 = a
  simp

@[simp] theorem squareCoeff_ofCoefficients_one (a b : R) :
    squareCoeff R 1 (squareOfCoefficients R a b) = b := by
  change (C a + C b * X).coeff 1 = b
  simp

theorem square_reconstruct (x : Square R) :
    squareOfCoefficients R (squareCoeff R 0 x) (squareCoeff R 1 x) = x := by
  apply square_ext R
  intro n
  fin_cases n <;> simp

theorem squareCoeff_zero_mul (x y : Square R) :
    squareCoeff R 0 (x * y) = squareCoeff R 0 x * squareCoeff R 0 y := by
  induction x using Quotient.inductionOn' with
  | _ f =>
    induction y using Quotient.inductionOn' with
    | _ g => exact Polynomial.mul_coeff_zero f g

theorem squareCoeff_one_mul (x y : Square R) :
    squareCoeff R 1 (x * y) =
      squareCoeff R 0 x * squareCoeff R 1 y + squareCoeff R 1 x * squareCoeff R 0 y := by
  induction x using Quotient.inductionOn' with
  | _ f =>
    induction y using Quotient.inductionOn' with
    | _ g => exact Polynomial.mul_coeff_one f g

#print axioms square_ext
#print axioms square_reconstruct
#print axioms squareCoeff_zero_mul
#print axioms squareCoeff_one_mul

end TruncatedPolynomialCube433
