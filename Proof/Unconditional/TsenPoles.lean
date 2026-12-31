module

-- Adapted for this project from Nyll/AlgebraicCurves/Cohomology/RiemannRoch/Spaces/CoefficientsAevalMemLSpace.lean (dd6dad148c10d51f94b4d1972d89a4fcaff89314).
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


public import Unconditional.FrobSections

@[expose] public section


/-!
# Pole bounds for the coefficients of a homogeneous substitution

This is the pole-control step of the Riemann--Roch proof of Tsen's theorem
(Stacks Project, Tag 03RD). Multiplication is supplied by the existing divisor theory.
-/



noncomputable section

open scoped BigOperators

namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor

private theorem mul_mem_lSpace_add {K F : Type} [Field K] [Field F] [Algebra K F]
    [IsFunctionField K F] {D E : Divisor K F} {a b : F} (ha : a ∈ L D) (hb : b ∈ L E) :
    a*b ∈ L (D+E) := by
  simpa using Count.mulPow ha hb 1

private theorem one_mem_lSpace_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    [IsFunctionField K F] : (1:F) ∈ L (0 : Divisor K F) :=
  mem_L_zero.mpr isAlgebraic_one


private theorem mul_coefficients_mem_lSpace
    {K F τ : Type} [Field K] [Field F] [Algebra K F] [IsFunctionField K F]
    {D E : Divisor K F} {p q : MvPolynomial τ F}
    (hp : p ∈ MvPolynomial.coeffsIn τ (L D))
    (hq : q ∈ MvPolynomial.coeffsIn τ (L E)) :
    p * q ∈ MvPolynomial.coeffsIn τ (L (D + E)) := by
  have h : p * q ∈ MvPolynomial.coeffsIn τ (L D * L E) := by
    rw [MvPolynomial.coeffsIn_mul]
    exact Submodule.mul_mem_mul hp hq
  have hle : L D * L E ≤ L (D + E) :=
    Submodule.mul_le.mpr fun _ ha _ hb => mul_mem_lSpace_add ha hb
  intro a
  exact hle (h a)

private theorem pow_coefficients_mem_lSpace
    {K F τ : Type} [Field K] [Field F] [Algebra K F] [IsFunctionField K F]
    {D : Divisor K F} {p : MvPolynomial τ F}
    (hp : p ∈ MvPolynomial.coeffsIn τ (L D)) (n : ℕ) :
    p ^ n ∈ MvPolynomial.coeffsIn τ (L (n • D)) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact MvPolynomial.one_coeffsIn.mpr one_mem_lSpace_zero
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_coefficients_mem_lSpace ih hp

/-- Substitution of polynomials with coefficients in L(D) into a degree-d homogeneous
form with coefficients in L(E) has all coefficients in L(E + dD). -/
theorem coefficients_aeval_mem_lSpace_of_isHomogeneous
    {K F σ τ : Type} [Field K] [Field F] [Algebra K F] [IsFunctionField K F]
    {d : ℕ} (p : MvPolynomial σ F) (q : σ → MvPolynomial τ F)
    (D E : Divisor K F) (hhom : p.IsHomogeneous d)
    (hp : ∀ a : σ →₀ ℕ, p.coeff a ∈ L E)
    (hq : ∀ i : σ, ∀ a : τ →₀ ℕ, (q i).coeff a ∈ L D) :
    ∀ a : τ →₀ ℕ, (MvPolynomial.aeval q p).coeff a ∈ L (E + d • D) := by
  classical
  have hpoly : MvPolynomial.aeval q p ∈
      MvPolynomial.coeffsIn τ (L (E + d • D)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    apply (MvPolynomial.coeffsIn τ (L (E + d • D))).sum_mem
    intro a ha
    have hprod (s : Finset σ) :
        (∏ i ∈ s, q i ^ a i) ∈
          MvPolynomial.coeffsIn τ (L ((∑ i ∈ s, a i) • D)) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, zero_nsmul]
        exact MvPolynomial.one_coeffsIn.mpr one_mem_lSpace_zero
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, add_nsmul]
        exact mul_coefficients_mem_lSpace (pow_coefficients_mem_lSpace (hq i) (a i)) ih
    have hmon := hprod a.support
    rw [← hhom.degree_eq_sum_deg_support ha] at hmon
    exact mul_coefficients_mem_lSpace (MvPolynomial.C_mem_coeffsIn.mpr (hp a)) hmon
  exact hpoly

end GlobalProof.FF.Tsen
