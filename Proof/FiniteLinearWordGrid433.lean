module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-! A word of linear operators that is quadratic in each independent
parameter has an explicit coefficient indexed by a tuple in Fin 3. -/

noncomputable section

namespace LiftingAudit

set_option Elab.async false

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def finiteLinearWordEval433 : (n : ℕ) →
    (Fin n → Fin 3 → V →ₗ[k] V) → (Fin n → k) → V → V
  | 0, _, _, x => x
  | n + 1, L, t, x =>
      (∑ r : Fin 3, t 0 ^ r.val • L 0 r)
        (finiteLinearWordEval433 n (Fin.tail L) (Fin.tail t) x)

def finiteLinearWordCoeff433 : (n : ℕ) →
    (Fin n → Fin 3 → V →ₗ[k] V) → (Fin n → Fin 3) → V → V
  | 0, _, _, x => x
  | n + 1, L, r, x => L 0 (r 0) (finiteLinearWordCoeff433 n (Fin.tail L) (Fin.tail r) x)

theorem finiteLinearWordEval_expansion433 :
    ∀ (n : ℕ) (L : Fin n → Fin 3 → V →ₗ[k] V) (t : Fin n → k) (x : V),
      finiteLinearWordEval433 n L t x =
        ∑ r, (∏ i, t i ^ (r i).val) • finiteLinearWordCoeff433 n L r x := by
  intro n
  induction n with
  | zero =>
    intro L t x
    simp only [finiteLinearWordEval433, finiteLinearWordCoeff433, Fin.prod_univ_zero,
      Fintype.sum_unique, one_smul]
  | succ n ih =>
    intro L t x
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)
    have he (s : Fin 3 × (Fin n → Fin 3)) : e s = Fin.cons s.1 s.2 := rfl
    rw [← e.sum_comp]
    simp only [finiteLinearWordEval433, ih, LinearMap.sum_apply,
      map_sum, map_smul, Finset.smul_sum, he, Fintype.sum_prod_type,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, finiteLinearWordCoeff433,
      Fin.tail_cons]
    simp only [LinearMap.smul_apply, smul_smul, Fin.tail]
    rw [Finset.sum_comm]
    simp only [mul_comm]

theorem finiteLinearWordCoeff_constant433 :
    ∀ (n : ℕ) (L : Fin n → Fin 3 → V →ₗ[k] V),
      (∀ i, L i 0 = LinearMap.id) → ∀ x : V,
        finiteLinearWordCoeff433 n L (fun _ => 0) x = x := by
  intro n
  induction n with
  | zero => intro L h x; rfl
  | succ n ih =>
    intro L h x
    change L 0 0 (finiteLinearWordCoeff433 n (Fin.tail L) (fun _ => 0) x) = x
    rw [h 0, LinearMap.id_apply]
    exact ih (Fin.tail L) (fun i => h i.succ) x

#print axioms finiteLinearWordEval_expansion433
#print axioms finiteLinearWordCoeff_constant433

end LiftingAudit
