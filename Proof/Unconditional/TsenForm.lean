module

-- Adapted for this project from Nyll/AlgebraicCurves/Cohomology/RiemannRoch/Tsen.lean (dd6dad148c10d51f94b4d1972d89a4fcaff89314).
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


public import Unconditional.TsenCommon
public import Unconditional.TsenPoles

@[expose] public section


/-!
# Tsen's theorem for one-variable function fields

A positive-degree homogeneous form with more variables than its degree has a nonzero zero
over a finite extension of K(x), where K is algebraically closed.

The proof uses existing principal-divisor and Riemann--Roch results. It chooses bounded-pole
functions as unknowns, bounds the resulting coefficients, and solves the coordinate equations
over K by the Nullstellensatz dimension argument.
Reference: Stacks Project, Theorem 59.67.10, Tag 03RD.
-/



noncomputable section

open scoped BigOperators

namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor
set_option maxHeartbeats 960000

theorem form (K : Type) [Field K] [IsAlgClosed K] {F : Type} [Field F] [Algebra K F]
    [IsFunctionField K F]
    {n d : ℕ} (p : MvPolynomial (Fin n) F) (hp : p.IsHomogeneous d) (hd : 0 < d)
    (hdn : d < n) : ∃ y : Fin n → F, y ≠ 0 ∧ MvPolynomial.eval y p = 0 := by
  classical
  have hc : algebraicClosure K F = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  let E : Divisor K F := ∑ i ∈ p.support, poleDivisor (p.coeff i)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => poleDivisor_nonneg _
  have hcoeff (a : Fin n →₀ ℕ) : p.coeff a ∈ L E := by
    by_cases ha : a ∈ p.support
    · have hle : (poleDivisor (p.coeff a) : Divisor K F) ≤ E :=
        Finset.single_le_sum (f:=fun i => (poleDivisor (p.coeff i) : Divisor K F))
          (fun _ _ => poleDivisor_nonneg _) ha
      exact L_mono hle (valuation_le_exp_poleDivisor _)
    · rw [MvPolynomial.notMem_support_iff.mp ha]
      exact (L E).zero_mem
  obtain ⟨B,hm⟩ := Count.auxiliarySpace hc hE d
  let ell := fun A : Divisor K F => Module.finrank K (L A)
  let b := Module.finBasis K (L B)
  let e : Fin n × Fin (ell B) ≃ Fin (n * ell B) := finProdFinEquiv
  let q : Fin n → MvPolynomial (Fin (n * ell B)) F :=
    fun i => ∑ j, MvPolynomial.C (b j : F) * MvPolynomial.X (e (i, j))
  have hq (i : Fin n) :
      q i ∈ MvPolynomial.coeffsIn (Fin (n * ell B)) (L B) := by
    apply (MvPolynomial.coeffsIn (Fin (n * ell B)) (L B)).sum_mem
    intro j hj
    exact MvPolynomial.mul_X_mem_coeffsIn.mpr
      (MvPolynomial.C_mem_coeffsIn.mpr (b j).property)
  let P : MvPolynomial (Fin (n * ell B)) F := MvPolynomial.aeval q p
  have hPcoeff (a : Fin (n * ell B) →₀ ℕ) : P.coeff a ∈ L (E + d • B) :=
    coefficients_aeval_mem_lSpace_of_isHomogeneous p q B E hp hcoeff hq a
  have hpzero : MvPolynomial.eval (0 : Fin n → F) p = 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact hp.coeff_eq_zero (by rw [map_zero]; omega)
  have hqzero (i : Fin n) :
      MvPolynomial.aeval (0 : Fin (n * ell B) → F) (q i) = 0 := by
    simp only [q, map_sum, map_mul, MvPolynomial.aeval_X, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  have hPzero : MvPolynomial.eval (0 : Fin (n * ell B) → F) P = 0 := by
    change MvPolynomial.aeval (0 : Fin (n * ell B) → F) (MvPolynomial.aeval q p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hzq : (fun i => MvPolynomial.aeval (0 : Fin (n * ell B) → F) (q i)) = 0 :=
      funext hqzero
    rw [hzq]
    exact hpzero
  have hdim : Module.finrank K (L (E + d • B)) < n * ell B := by
    change ell (E + d • B) < n * ell B
    rw [mul_comm]
    exact hm.trans_le (Nat.mul_le_mul_left _ hdn)
  obtain ⟨z, hz, hPz⟩ := MvPolynomial.exists_ne_zero_eval_eq_zero_of_finrank_lt
    P (L (E + d • B)) hPcoeff hPzero hdim
  let y : Fin n → F :=
    fun i => (b.equivFun.symm (fun j => z (e (i, j))) : L B)
  have hqeval (i : Fin n) :
      MvPolynomial.aeval (fun k => algebraMap K F (z k)) (q i) = y i := by
    dsimp only [q, y]
    rw [Module.Basis.equivFun_symm_apply]
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, Submodule.coe_sum, SetLike.val_smul,
      Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro j hj
    exact mul_comm _ _
  refine ⟨y, ?_, ?_⟩
  · intro hy
    apply hz
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    have hv : b.equivFun.symm (fun j => z (e (i, j))) = 0 :=
      Subtype.ext (congrFun hy i)
    have hc := congrArg (fun w => b.equivFun w j) hv
    simpa only [LinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply] using hc
  · change MvPolynomial.aeval (fun k => algebraMap K F (z k))
      (MvPolynomial.aeval q p) = 0 at hPz
    rw [MvPolynomial.comp_aeval_apply] at hPz
    simpa only [hqeval, MvPolynomial.aeval_eq_eval] using hPz

#print axioms form
end GlobalProof.FF.Tsen
