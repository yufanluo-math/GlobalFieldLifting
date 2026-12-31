module

public import TraceZeroScalarBracketCentralizer433
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The brackets of the literal trace-zero matrices additively generate
the trace-zero matrices in all ranks of the manuscript's perfect cases. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 950000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

def traceZeroMatrixBrackets (I k : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Set (Matrix I I k) :=
  {Z | ∃ X Y : Matrix I I k, X.trace = 0 ∧ Y.trace = 0 ∧ X * Y - Y * X = Z}

local notation "W" => AddSubgroup.closure (traceZeroMatrixBrackets I k)

private theorem traceZero_bracket_mem (X Y : Mat) (hx : X.trace = 0) (hy : Y.trace = 0) :
    X * Y - Y * X ∈ W :=
  AddSubgroup.subset_closure ⟨X, Y, hx, hy, rfl⟩

private theorem matrix_single_diagonal_difference_mem_bracket_span (i j : I) (a : k) :
    single i i a - single j j a ∈ W := by
  by_cases hij : i = j
  · subst j
    rw [sub_self]
    exact AddSubgroup.zero_mem W
  have hx := trace_single_eq_of_ne i j a hij
  have hy := trace_single_eq_of_ne j i (1 : k) (Ne.symm hij)
  simpa only [single_mul_single_same, mul_one, one_mul] using
    traceZero_bracket_mem (single i j a) (single j i 1) hx hy

private theorem matrix_single_mem_bracket_span
    (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0) (i j : I) (hij : i ≠ j) (a : k) :
    single i j a ∈ W := by
  rcases hrank with hn | htwo
  · obtain ⟨l, hli, hlj⟩ := matrix_exists_third_index433 hn hij
    have hx := trace_single_eq_of_ne i l a hli.symm
    have hy := trace_single_eq_of_ne l j (1 : k) hlj
    simpa only [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
      mul_one, sub_zero] using traceZero_bracket_mem (single i l a) (single l j 1) hx hy
  · let X : Mat := single i i 1 - single j j 1
    let Y : Mat := single i j (a / 2)
    have hx : X.trace = 0 := by
      simp only [X, Matrix.trace_sub, trace_single_eq_same, sub_self]
    have hy : Y.trace = 0 := trace_single_eq_of_ne i j _ hij
    have hs : X * Y - Y * X = single i j a := by
      have ha : a / 2 + a / 2 = a := by
        calc
          a / 2 + a / 2 = (a / 2) * 2 := by ring
          _ = a := div_mul_cancel₀ a htwo
      simp only [X, Y, Matrix.sub_mul, Matrix.mul_sub, single_mul_single_same,
        single_mul_single_of_ne _ _ _ _ hij.symm, mul_one, one_mul, sub_zero,
        zero_sub, sub_neg_eq_add, ← Matrix.single_add, ha]
    exact hs ▸ traceZero_bracket_mem X Y hx hy

theorem traceZeroMatrixBrackets_additive_span433 [Nonempty I]
    (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0) :
    W = (sl).toAddSubgroup := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le (sl).toAddSubgroup).mpr
    rintro _ ⟨X, Y, _, _, rfl⟩
    change Matrix.trace (X * Y - Y * X) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  · intro A hA
    let base : I := Classical.choice ‹Nonempty I›
    have hm (B : Mat) : B - single base base B.trace ∈ W := by
      induction B using Matrix.induction_on' with
      | h_zero =>
        rw [Matrix.trace_zero, Matrix.single_zero, sub_zero]
        exact AddSubgroup.zero_mem W
      | h_add B C hB hC =>
        rw [Matrix.trace_add, Matrix.single_add, add_sub_add_comm]
        exact AddSubgroup.add_mem W hB hC
      | h_std_basis i j a =>
        by_cases hij : i = j
        · subst j
          rw [trace_single_eq_same]
          exact matrix_single_diagonal_difference_mem_bracket_span i base a
        · rw [trace_single_eq_of_ne _ _ _ hij, Matrix.single_zero, sub_zero]
          exact matrix_single_mem_bracket_span hrank i j hij a
    have ht : A.trace = 0 := hA
    simpa only [ht, Matrix.single_zero, sub_zero] using hm A

#print axioms traceZeroMatrixBrackets_additive_span433

end LiftingAudit
