module

public import TraceZeroSparsePencilCoordinates433
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Two nonzero parameters eliminate the scalar representative ambiguity
in the same-row and same-column root pencils. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

private theorem sameRowScalar_eq433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (t : k) (ht : t ≠ 0) (U V W : Mat) (c : k)
    (h : B[E[i, j], U] + t • B[E[i, r], V] =
      B[E[i, j], W] + t • B[E[i, r], W] + c • (1 : Mat)) :
    t * (U r i - V r i) = V j i - U j i := by
  have hWri : -(U r i) = -(W r i) := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hjr.symm,
      traceZeroBracketUnit_entry_outside433 V hir.symm hjr,
      traceZeroBracketUnit_entry_outside433 W hir.symm hjr, smul_zero, add_zero,
      traceZeroBracketUnit_entry_column433 U hir.symm, traceZeroBracketUnit_entry_column433 W hir.symm]
      using congrArg (fun A : Mat => A r j) h
  have hc_r : t * (U r i - V r i) = c := by
    have hrr := congrArg (fun A : Mat => A r r) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      traceZeroBracketUnit_entry_outside433 U hir.symm hjr.symm,
      traceZeroBracketUnit_entry_outside433 W hir.symm hjr.symm, zero_add,
      traceZeroBracketUnit_entry_column433 V hir.symm, traceZeroBracketUnit_entry_column433 W hir.symm] at hrr
    rw [← hWri] at hrr
    linear_combination hrr
  have hWji : -(V j i) = -(W j i) := by
    apply mul_left_cancel₀ ht
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hjr,
      traceZeroBracketUnit_entry_outside433 U hij.symm hjr.symm,
      traceZeroBracketUnit_entry_outside433 W hij.symm hjr.symm, smul_eq_mul, mul_zero, zero_add, add_zero,
      traceZeroBracketUnit_entry_column433 V hij.symm, traceZeroBracketUnit_entry_column433 W hij.symm]
      using congrArg (fun A : Mat => A j r) h
  have hc_j : V j i - U j i = c := by
    have hjj := congrArg (fun A : Mat => A j j) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      traceZeroBracketUnit_entry_outside433 V hij.symm hjr,
      traceZeroBracketUnit_entry_outside433 W hij.symm hjr,
      traceZeroBracketUnit_entry_column433 U hij.symm, traceZeroBracketUnit_entry_column433 W hij.symm,
      smul_eq_mul, mul_one] at hjj
    rw [← hWji] at hjj
    linear_combination hjj
  exact hc_r.trans hc_j.symm

private theorem sameColumnScalar_eq433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j)
    (t : k) (ht : t ≠ 0) (U V W : Mat) (c : k)
    (h : B[E[i, j], U] + t • B[E[r, j], V] =
      B[E[i, j], W] + t • B[E[r, j], W] + c • (1 : Mat)) :
    t * (V j r - U j r) = U j i - V j i := by
  have hWjr : U j r = W j r := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hir,
      traceZeroBracketUnit_entry_outside433 V hir hrj,
      traceZeroBracketUnit_entry_outside433 W hir hrj, smul_zero, add_zero,
      traceZeroBracketUnit_entry_row433 U hrj, traceZeroBracketUnit_entry_row433 W hrj]
      using congrArg (fun A : Mat => A i r) h
  have hc_r : t * (V j r - U j r) = c := by
    have hrr := congrArg (fun A : Mat => A r r) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      traceZeroBracketUnit_entry_outside433 U hir.symm hrj,
      traceZeroBracketUnit_entry_outside433 W hir.symm hrj, zero_add,
      traceZeroBracketUnit_entry_row433 V hrj, traceZeroBracketUnit_entry_row433 W hrj] at hrr
    rw [← hWjr] at hrr
    linear_combination hrr
  have hWji : V j i = W j i := by
    apply mul_left_cancel₀ ht
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hir.symm,
      traceZeroBracketUnit_entry_outside433 U hir.symm hij,
      traceZeroBracketUnit_entry_outside433 W hir.symm hij, smul_eq_mul, mul_zero, zero_add, add_zero,
      traceZeroBracketUnit_entry_row433 V hij, traceZeroBracketUnit_entry_row433 W hij]
      using congrArg (fun A : Mat => A r i) h
  have hc_i : U j i - V j i = c := by
    have hii := congrArg (fun A : Mat => A i i) h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      traceZeroBracketUnit_entry_outside433 V hir hij,
      traceZeroBracketUnit_entry_outside433 W hir hij,
      traceZeroBracketUnit_entry_row433 U hij, traceZeroBracketUnit_entry_row433 W hij,
      smul_eq_mul, mul_one] at hii
    rw [← hWji] at hii
    linear_combination hii
  exact hc_r.trans hc_i.symm

theorem traceZeroWeightedSameRow_entry433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (U V : Mat)
    (h : ∀ t : k, ∃ W : Mat, ∃ c : k, B[E[i, j], U] + t • B[E[i, r], V] =
      B[E[i, j], W] + t • B[E[i, r], W] + c • (1 : Mat)) :
    U r i = V r i := by
  obtain ⟨Wa, ca, hWa⟩ := h a
  obtain ⟨Wb, cb, hWb⟩ := h b
  have hv := (sameRowScalar_eq433 hij hir hjr a ha U V Wa ca hWa).trans
    (sameRowScalar_eq433 hij hir hjr b hb U V Wb cb hWb).symm
  have hz : (a - b) * (U r i - V r i) = 0 := by rw [sub_mul, sub_eq_zero]; exact hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))

theorem traceZeroWeightedSameColumn_entry433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j)
    (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (U V : Mat)
    (h : ∀ t : k, ∃ W : Mat, ∃ c : k, B[E[i, j], U] + t • B[E[r, j], V] =
      B[E[i, j], W] + t • B[E[r, j], W] + c • (1 : Mat)) :
    U j r = V j r := by
  obtain ⟨Wa, ca, hWa⟩ := h a
  obtain ⟨Wb, cb, hWb⟩ := h b
  have hv := (sameColumnScalar_eq433 hij hir hrj a ha U V Wa ca hWa).trans
    (sameColumnScalar_eq433 hij hir hrj b hb U V Wb cb hWb).symm
  have hz : (a - b) * (V j r - U j r) = 0 := by rw [sub_mul, sub_eq_zero]; exact hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))).symm

#print axioms traceZeroWeightedSameRow_entry433
#print axioms traceZeroWeightedSameColumn_entry433

end LiftingAudit
