module

public import FiniteLinearWordGrid433
public import TraceZeroTransvectionPreservesRoot433

@[expose] public section


/-! Actual words of elementary conjugations, their polynomial coefficients,
and preservation of the original root condition at every finite-field point. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Directions" => { P : Mat // P * P = 0 }

def traceZeroTransvectionWordEval433 {n : ℕ} (P : Fin n → Directions) (t : Fin n → k)
    (N : sl) : sl :=
  finiteLinearWordEval433 n (fun i => traceZeroConjugationCoefficient433 (P i).val (P i).property) t N

def traceZeroTransvectionWordCoeff433 {n : ℕ} (P : Fin n → Directions) (r : Fin n → Fin 3)
    (N : sl) : sl :=
  finiteLinearWordCoeff433 n (fun i => traceZeroConjugationCoefficient433 (P i).val (P i).property) r N

theorem traceZeroTransvectionWord_expansion433 {n : ℕ} (P : Fin n → Directions) (t : Fin n → k) (N : sl) :
    traceZeroTransvectionWordEval433 P t N =
      ∑ r, (∏ i, t i ^ (r i).val) • traceZeroTransvectionWordCoeff433 P r N :=
  finiteLinearWordEval_expansion433 n _ t N

theorem traceZeroTransvectionWord_constant433 {n : ℕ} (P : Fin n → Directions) (N : sl) :
    traceZeroTransvectionWordCoeff433 P (fun _ => 0) N = N :=
  finiteLinearWordCoeff_constant433 n _ (fun _ => rfl) N

theorem traceZeroTransvectionWord_head433 {n : ℕ} (P : Fin (n + 1) → Directions)
    (t : Fin (n + 1) → k) (N : sl) :
    (traceZeroTransvectionWordEval433 P t N : Mat) =
      ((1 : Mat) + t 0 • (P 0).val) * (traceZeroTransvectionWordEval433 (Fin.tail P) (Fin.tail t) N : Mat) *
        (1 - t 0 • (P 0).val) := by
  rw [traceZeroConjugationCoefficient_eval433 (P 0).val (P 0).property]
  let X := traceZeroTransvectionWordEval433 (Fin.tail P) (Fin.tail t) N
  change (((∑ r : Fin 3, t 0 ^ r.val • traceZeroConjugationCoefficient433 (P 0).val (P 0).property r) X : sl) : Mat) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, X]

theorem traceZeroTransvectionWord_is_root433 :
    ∀ (n : ℕ) (P : Fin n → Directions) (t : Fin n → k) (N : sl),
      (N : Mat) ∈ traceZeroMatrixRoots I k →
        (traceZeroTransvectionWordEval433 P t N : Mat) ∈ traceZeroMatrixRoots I k := by
  intro n
  induction n with
  | zero => intro P t N hN; exact hN
  | succ n ih =>
    intro P t N hN
    rw [traceZeroTransvectionWord_head433]
    exact traceZeroTransvectionPreservesRoot433 (P 0).val _ (P 0).property
      (ih (Fin.tail P) (Fin.tail t) N hN) (t 0)

#print axioms traceZeroTransvectionWord_expansion433
#print axioms traceZeroTransvectionWord_constant433
#print axioms traceZeroTransvectionWord_head433
#print axioms traceZeroTransvectionWord_is_root433

end LiftingAudit
