module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section


/-! Bounded multivariable monomials on the full finite-field grid
separate their vector coefficients. -/

noncomputable section

namespace LiftingAudit

open Polynomial

set_option Elab.async false

variable {k V : Type*} [Field k] [Fintype k] [AddCommGroup V] [Module k V]

private theorem finiteFieldBoundedScalar433 {d : ℕ} (hd : d ≤ Fintype.card k)
    (c : Fin d → k) (h : ∀ x : k, (∑ i, c i * x ^ i.val) = 0) :
    ∀ i, c i = 0 := by
  classical
  let f := fun i : Fin d => Polynomial.monomial i.val (c i)
  let P := ∑ i, f i
  have hp : ∀ x : k, P.eval x = 0 := by
    intro x
    simpa only [P, f, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h x
  have hP : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le Finset.univ f
      intro i _
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    have hroots : (Finset.univ : Finset k).val ⊆ P.roots := by
      intro x _
      exact (Polynomial.mem_roots hne).mpr (hp x)
    have hcard := Polynomial.card_le_degree_of_subset_roots hroots
    rw [Finset.card_univ] at hcard
    have hc : 0 < Fintype.card k := Fintype.card_pos
    omega
  intro i
  have hc : P.coeff i.val = c i := by
    change (∑ j, f j).coeff i.val = c i
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ hji
      apply Polynomial.coeff_monomial_of_ne
      intro hval
      exact hji (Fin.ext hval.symm)
    · simp
  rw [hP, Polynomial.coeff_zero] at hc
  exact hc.symm

theorem finiteFieldBoundedVector433 {d : ℕ} (hd : d ≤ Fintype.card k)
    (c : Fin d → V) (h : ∀ x : k, (∑ i, x ^ i.val • c i) = 0) :
    ∀ i, c i = 0 := by
  intro i
  apply (Module.forall_dual_apply_eq_zero_iff k (c i)).mp
  intro l
  apply finiteFieldBoundedScalar433 hd (fun j => l (c j)) _ i
  intro x
  have hz := congrArg l (h x)
  simpa only [map_sum, map_smul, map_zero, smul_eq_mul, mul_comm] using hz

theorem finiteFieldBoundedGrid433 {d : ℕ} (hd : d ≤ Fintype.card k) :
    ∀ (n : ℕ) (c : (Fin n → Fin d) → V),
    (∀ x : Fin n → k, (∑ r, (∏ i, x i ^ (r i).val) • c r) = 0) → ∀ r, c r = 0 := by
  intro n
  induction n with
  | zero =>
    intro c h r
    simpa only [Fintype.sum_unique, Fin.prod_univ_zero, one_smul,
      Subsingleton.elim (default : Fin 0 → Fin d) r] using h (Fin.elim0 : Fin 0 → k)
  | succ n ih =>
    intro c h r
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)
    have he (s : Fin d × (Fin n → Fin d)) : e s = Fin.cons s.1 s.2 := rfl
    have htail (i : Fin d) (x : Fin n → k) :
        (∑ s, (∏ j, x j ^ (s j).val) • c (Fin.cons i s)) = 0 := by
      apply finiteFieldBoundedVector433 hd
        (fun i => ∑ s, (∏ j, x j ^ (s j).val) • c (Fin.cons i s)) _ i
      intro t
      have hz := h (Fin.cons t x)
      rw [← e.sum_comp] at hz
      simpa only [he, Fintype.sum_prod_type, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, mul_smul, ← Finset.smul_sum] using hz
    have hz := ih (fun s => c (Fin.cons (r 0) s)) (htail (r 0)) (Fin.tail r)
    rwa [Fin.cons_self_tail] at hz

#print axioms finiteFieldBoundedVector433
#print axioms finiteFieldBoundedGrid433

end LiftingAudit
