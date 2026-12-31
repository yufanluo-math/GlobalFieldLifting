module

public import FiniteFieldBoundedGrid433

@[expose] public section


/-! The linear term of the even-characteristic trace test is separated
from the Frobenius-shifted quadratic part, including the overlap in
degree two when the Frobenius exponent is two. -/

noncomputable section

namespace LiftingAudit

open Polynomial

set_option Elab.async false

variable {k : Type*} [Field k] [Fintype k]

theorem finiteFieldLinearFrobeniusCoefficient433 {m : ℕ}
    (hm : 2 ≤ m) (hcard : m + 2 < Fintype.card k) (a b : Fin 3 → k)
    (h : ∀ t : k, (∑ i, t ^ (i : Fin 3).val * a i) +
      (∑ i, t ^ (m + (i : Fin 3).val) * b i) = 0) : a 1 = 0 := by
  let A := fun i : Fin 3 => Polynomial.monomial i.val (a i)
  let B := fun i : Fin 3 => Polynomial.monomial (m + i.val) (b i)
  let P := (∑ i, A i) + ∑ i, B i
  have hA : (∑ i, A i).natDegree ≤ m + 2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ A
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hB : (∑ i, B i).natDegree ≤ m + 2 := by
    apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ B
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  have hdeg : P.natDegree < Fintype.card k :=
    (Polynomial.natDegree_add_le _ _).trans_lt ((max_le hA hB).trans_lt hcard)
  have heval (t : k) : P.eval t = 0 := by
    simpa only [P, A, B, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, mul_comm] using h t
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    P (f := id) Function.injective_id heval hdeg
  have hc : P.coeff 1 = a 1 := by
    simp only [P, A, B, Polynomial.coeff_add, Fin.sum_univ_three]
    have h₀ : m ≠ 1 := by omega
    have h₁ : m ≠ 0 := by omega
    simp [Polynomial.coeff_monomial, h₀, h₁]
  rw [hzero, Polynomial.coeff_zero] at hc
  exact hc.symm

#print axioms finiteFieldLinearFrobeniusCoefficient433

end LiftingAudit
