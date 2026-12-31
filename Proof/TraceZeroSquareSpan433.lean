module

public import TraceZeroScalarBracketCentralizer433
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The characteristic-two squares in the original trace-zero matrices
generate the whole trace-zero space under addition. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 950000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

def traceZeroMatrixSquares (I k : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Set (Matrix I I k) :=
  {Z | ∃ X : Matrix I I k, X.trace = 0 ∧ X * X = Z}

local notation "W" => AddSubgroup.closure (traceZeroMatrixSquares I k)

omit [Fintype I] [DecidableEq I] in
private theorem finiteField_exists_sq433 [Finite k] (h2 : (2 : k) = 0) (a : k) :
    ∃ b : k, b * b = a := by
  apply (Finite.surjective_of_injective (f := fun b : k => b * b)) _ a
  intro x y hxy
  change x * x = y * y at hxy
  have h : (x - y) * (x - y) = x * x + y * y - (2 : k) * x * y := by ring
  rw [h2, zero_mul, zero_mul, sub_zero, hxy, ← two_mul, h2, zero_mul] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)

private theorem diagonal_difference_squares433 [Finite k] (h2 : (2 : k) = 0)
    (i j : I) (a : k) : (single i i a - single j j a : Mat) ∈ W := by
  by_cases hij : i = j
  · subst j
    rw [sub_self]
    exact AddSubgroup.zero_mem W
  obtain ⟨b, hb⟩ := finiteField_exists_sq433 h2 a
  let X : Mat := single i i b - single j j b
  have hx : X.trace = 0 := by
    change (single i i b - single j j b : Mat).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]
  have hn (x : k) : -x = x := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_mul, h2, zero_mul]
  apply AddSubgroup.subset_closure
  refine ⟨X, hx, ?_⟩
  simp only [X, sub_mul, mul_sub, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_of_ne _ _ _ _ (Ne.symm hij),
    sub_zero, zero_sub, sub_neg_eq_add, hb]
  have hj : -(single j j a : Mat) = single j j a := by rw [Matrix.single_neg, hn]
  rw [sub_eq_add_neg, hj]

private theorem offDiagonal_squares433 (hn : 3 ≤ Fintype.card I) (i j : I) (hij : i ≠ j)
    (a : k) : (single i j a : Mat) ∈ W := by
  obtain ⟨l, hli, hlj⟩ := matrix_exists_third_index433 hn hij
  let H : Mat := single i i 1 - single l l 1
  let N : Mat := single i j a
  have hH : H.trace = 0 := by
    change (single i i 1 - single l l 1 : Mat).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]
  have hN : N.trace = 0 := trace_single_eq_of_ne i j a hij
  have hsum : (H + N).trace = 0 := by rw [Matrix.trace_add, hH, hN, zero_add]
  have hHN : H * N = N := by
    simp only [H, N, sub_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hli, one_mul, sub_zero]
  have hNH : N * H = 0 := by
    simp only [H, N, mul_sub, single_mul_single_of_ne _ _ _ _ (Ne.symm hij),
      single_mul_single_of_ne _ _ _ _ (Ne.symm hlj), sub_self]
  have hNN : N * N = 0 := single_mul_single_of_ne a i j i (Ne.symm hij) a
  have hs : (H + N) * (H + N) - H * H = N := by
    simp only [add_mul, mul_add, hHN, hNH, hNN, add_zero, add_sub_cancel_left]
  change N ∈ W
  rw [← hs]
  apply AddSubgroup.sub_mem W
  · exact AddSubgroup.subset_closure ⟨H + N, hsum, rfl⟩
  · exact AddSubgroup.subset_closure ⟨H, hH, rfl⟩

theorem traceZero_square_trace433 (h2 : (2 : k) = 0) (X : Mat) :
    (X * X).trace = X.trace ^ 2 := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add B C hB hC =>
    have hsum : ((B + C) * (B + C)).trace =
        (B * B).trace + (C * C).trace + 2 * (B * C).trace := by
      simp only [add_mul, mul_add, Matrix.trace_add, Matrix.trace_mul_comm C B, two_mul]
      abel
    rw [hsum, hB, hC, h2, zero_mul, add_zero, Matrix.trace_add]
    calc
      B.trace ^ 2 + C.trace ^ 2 =
          (B.trace + C.trace) ^ 2 - (2 : k) * B.trace * C.trace := by ring
      _ = (B.trace + C.trace) ^ 2 := by rw [h2, zero_mul, zero_mul, sub_zero]
  | h_std_basis i j a =>
    by_cases hij : i = j
    · subst j
      simp only [Matrix.single_mul_single_same, Matrix.trace_single_eq_same, pow_two]
    · simp only [Matrix.single_mul_single_of_ne a i j i (Ne.symm hij) a,
        Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.trace_zero, zero_pow (by decide : 2 ≠ 0)]

theorem traceZeroMatrixSquares_additive_span433 [Finite k] [Nonempty I]
    (h2 : (2 : k) = 0) (hn : 3 ≤ Fintype.card I) :
    W = (sl).toAddSubgroup := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le (sl).toAddSubgroup).mpr
    rintro _ ⟨X, hx, rfl⟩
    change Matrix.trace (X * X) = 0
    rw [traceZero_square_trace433 h2 X, hx, zero_pow (by decide)]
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
          exact diagonal_difference_squares433 h2 i base a
        · rw [trace_single_eq_of_ne _ _ _ hij, Matrix.single_zero, sub_zero]
          exact offDiagonal_squares433 hn i j hij a
    have ht : A.trace = 0 := hA
    simpa only [ht, Matrix.single_zero, sub_zero] using hm A

#print axioms traceZero_square_trace433
#print axioms traceZeroMatrixSquares_additive_span433

end LiftingAudit
