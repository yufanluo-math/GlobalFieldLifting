module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section


noncomputable section
set_option maxHeartbeats 2400000

namespace LiftingCharZero.TameJordan

open Polynomial

variable (R : Type*) [CommRing R]

/-- The actual truncated polynomial algebra with monomial relation
`X^n = 0` used for a Jordan block of length `n`. -/
abbrev Truncated (n : ℕ) := AdjoinRoot ((X : R[X]) ^ n)

/-- The literal nilpotent variable in the truncated polynomial algebra. -/
def truncatedRoot (n : ℕ) : Truncated R n := AdjoinRoot.root ((X : R[X]) ^ n)

@[simp]
theorem truncatedRoot_pow (n : ℕ) : truncatedRoot R n ^ n = 0 := by
  have h := AdjoinRoot.eval₂_root ((X : R[X]) ^ n)
  simpa only [eval₂_pow, eval₂_X, truncatedRoot] using h

/-- The polynomial defining the arithmetic tame substitution. -/
def frobeniusPolynomial (Q : ℕ) : R[X] := (1 + X) ^ Q - 1

@[simp]
theorem frobeniusPolynomial_coeff_zero (Q : ℕ) : (frobeniusPolynomial R Q).coeff 0 = 0 := by
  simp [frobeniusPolynomial, coeff_one_add_X_pow]

@[simp]
theorem frobeniusPolynomial_coeff_one (Q : ℕ) : (frobeniusPolynomial R Q).coeff 1 = (Q : R) := by
  rw [frobeniusPolynomial, coeff_sub, coeff_one_add_X_pow, Nat.choose_one_right, coeff_one]
  simp

/-- The arithmetic substitution is divisible by `X`, with quotient
having literal constant coefficient `Q`. -/
theorem frobeniusPolynomial_factor (Q : ℕ) :
    ∃ B : R[X], frobeniusPolynomial R Q = X * B ∧ B.coeff 0 = (Q : R) := by
  obtain ⟨B, hB⟩ := (Polynomial.X_dvd_iff.mpr (frobeniusPolynomial_coeff_zero R Q))
  refine ⟨B, hB, ?_⟩
  have h := congrArg (fun f : R[X] => f.coeff 1) hB
  change (frobeniusPolynomial R Q).coeff 1 = (X * B).coeff 1 at h
  rw [frobeniusPolynomial_coeff_one, ← pow_one X, coeff_X_pow_mul'] at h
  simpa using h.symm

/-- The actual new value of the truncated variable. -/
def frobeniusRoot (n Q : ℕ) : Truncated R n := (1 + truncatedRoot R n) ^ Q - 1

theorem frobeniusRoot_eq_aeval (n Q : ℕ) :
    frobeniusRoot R n Q = aeval (truncatedRoot R n) (frobeniusPolynomial R Q) := by
  simp [frobeniusRoot, frobeniusPolynomial]

/-- The new value is nilpotent to the same specified truncation depth. -/
theorem frobeniusRoot_pow (n Q : ℕ) : frobeniusRoot R n Q ^ n = 0 := by
  obtain ⟨B, hB, _⟩ := frobeniusPolynomial_factor R Q
  rw [frobeniusRoot_eq_aeval, hB, map_mul, aeval_X, mul_pow, truncatedRoot_pow, zero_mul]

/-- The genuine arithmetic substitution on the truncated Jordan block,
namely evaluation at `(1+t)^Q-1`. -/
def frobeniusSubstitute (n Q : ℕ) : Truncated R n →ₐ[R] Truncated R n :=
  AdjoinRoot.liftAlgHom ((X : R[X]) ^ n) (Algebra.ofId R (Truncated R n))
    (frobeniusRoot R n Q) (by rw [eval₂_pow, eval₂_X, frobeniusRoot_pow])

@[simp]
theorem frobeniusSubstitute_root (n Q : ℕ) :
    frobeniusSubstitute R n Q (truncatedRoot R n) = frobeniusRoot R n Q := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Frobenius substitution intertwines multiplication by the original
Jordan unipotent `1+t` with multiplication by its exact `Q`th power. -/
theorem frobeniusSubstitute_unipotent_intertwine (n Q : ℕ) (x : Truncated R n) :
    frobeniusSubstitute R n Q ((1 + truncatedRoot R n) * x) =
      (1 + truncatedRoot R n) ^ Q * frobeniusSubstitute R n Q x := by
  rw [map_mul, map_add, map_one, frobeniusSubstitute_root, frobeniusRoot]
  congr 1
  abel

#print axioms frobeniusPolynomial_factor
#print axioms frobeniusSubstitute_root
#print axioms frobeniusSubstitute_unipotent_intertwine

end LiftingCharZero.TameJordan
