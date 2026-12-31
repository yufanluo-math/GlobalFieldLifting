module

public import FiniteFieldFrobeniusEndBasis433
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-! Degree and nonidentity for the nonzero Frobenius indices in the
manuscript's even-characteristic range. -/

noncomputable section

namespace LiftingAudit

open Polynomial

set_option Elab.async false

theorem finiteFieldExists_pow_ne_self433 {k : Type*} [Field k] [Fintype k]
    {m : ℕ} (hₘ : 2 ≤ m) (hmk : m < Fintype.card k) : ∃ t : k, t ^ m ≠ t := by
  by_contra h
  have hEval (t : k) : t ^ m = t := by
    by_contra hne
    exact h ⟨t, hne⟩
  let P : k[X] := monomial m 1 - monomial 1 1
  have hDeg : P.natDegree < Fintype.card k :=
    (natDegree_sub_le _ _).trans_lt
      (max_lt_iff.mpr ⟨(natDegree_monomial_le _).trans_lt hmk,
        (natDegree_monomial_le _).trans_lt (by omega)⟩)
  have hP (t : k) : P.eval t = 0 := by
    simp only [P, eval_sub, eval_monomial, one_mul, pow_one, hEval, sub_self]
  have hZero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := id) Function.injective_id hP hDeg
  have hCoeff : P.coeff m = 1 := by
    have hne : 1 ≠ m := by omega
    simp only [P, coeff_sub, coeff_monomial, if_neg hne, sub_zero]
    rfl
  rw [hZero, coeff_zero] at hCoeff
  exact zero_ne_one hCoeff

theorem finiteFieldEvenFrobeniusBounds433 (F k : Type*) [Field F] [Fintype F] [Field k]
    [Fintype k] [Algebra F k] (hF : Fintype.card F = 2) (hk : 8 ≤ Fintype.card k)
    (s : Fin (Module.finrank F k)) (hs : 0 < s.val) :
    2 ≤ Fintype.card F ^ s.val ∧
      Fintype.card F ^ s.val + 2 < Fintype.card k ∧
      ∃ t : k, t ^ (Fintype.card F ^ s.val) ≠ t := by
  let m := Fintype.card F ^ s.val
  have h₂ : 2 ≤ m := hF.ge.trans (Nat.le_pow hs)
  have hkpow : Fintype.card k = Fintype.card F ^ Module.finrank F k := Module.card_eq_pow_finrank
  have hmul : 2 * m ≤ Fintype.card k := by
    change 2 * (Fintype.card F ^ s.val) ≤ _
    rw [← hF, ← pow_succ', hkpow]
    exact Nat.pow_le_pow_right (n := Fintype.card F) (by omega) s.isLt
  have hb : m + 2 < Fintype.card k := by omega
  exact ⟨h₂, hb, finiteFieldExists_pow_ne_self433 h₂ (by omega)⟩

#print axioms finiteFieldExists_pow_ne_self433
#print axioms finiteFieldEvenFrobeniusBounds433

end LiftingAudit
