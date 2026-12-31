module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel

@[expose] public section


/-! The actual rank-one square-zero matrices generate the trace-zero
space as an additive group, with no division by the dimension. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1100000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k

def traceZeroMatrixRoots (I k : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Set (Matrix I I k) := {A | A.trace = 0 ∧ A.rank = 1 ∧ A * A = 0}

local notation "W" => AddSubgroup.closure (traceZeroMatrixRoots I k)

omit [DecidableEq I] in
private theorem rank_pos_of_nonzero_entry {A : Mat} {i j : I} (h : A i j ≠ 0) : 1 ≤ A.rank := by
  let B := A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hB : B.det ≠ 0 := by simpa only [B, Matrix.det_fin_one, Matrix.submatrix_apply] using h
  have hr : B.rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hB
  rw [← hr]
  exact Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)

omit [Fintype I] in
private theorem single_as_vecMulVec (i j : I) (a : k) :
    (single i j a : Mat) = vecMulVec (Pi.single i a) (Pi.single j 1) := by
  ext s t
  by_cases hs : i = s <;> by_cases ht : j = t <;>
    simp [Matrix.vecMulVec_apply, Matrix.single, hs, ht, eq_comm]

private theorem single_mem_root_span {i j : I} (hij : i ≠ j) (a : k) :
    (single i j a : Mat) ∈ W := by
  by_cases ha : a = 0
  · rw [ha, Matrix.single_zero]
    exact AddSubgroup.zero_mem W
  apply AddSubgroup.subset_closure
  have hRank : (single i j a : Mat).rank = 1 := by
    apply le_antisymm
    · rw [single_as_vecMulVec]
      exact Matrix.rank_vecMulVec_le _ _
    · apply rank_pos_of_nonzero_entry (i := i) (j := j)
      simpa using ha
  exact ⟨trace_single_eq_of_ne i j a hij, hRank,
    Matrix.single_mul_single_of_ne a i j i hij.symm a⟩

private theorem diagonal_difference_mem_root_span (i j : I) (a : k) :
    (single i i a - single j j a : Mat) ∈ W := by
  by_cases hij : i = j
  · subst j
    rw [sub_self]
    exact AddSubgroup.zero_mem W
  by_cases ha : a = 0
  · rw [ha, Matrix.single_zero, Matrix.single_zero, sub_self]
    exact AddSubgroup.zero_mem W
  let w : I → k := Pi.single i a - Pi.single j a
  let v : I → k := Pi.single i 1 + Pi.single j 1
  let A : Mat := vecMulVec w v
  have hDot : v ⬝ᵥ w = 0 := by
    simp [v, w, dotProduct_sub, hij, Ne.symm hij]
  have htr : A.trace = 0 := by
    change (vecMulVec w v).trace = 0
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hDot]
  have hSq : A * A = 0 := by
    change vecMulVec w v * vecMulVec w v = 0
    rw [vecMulVec_mul_vecMulVec, hDot, zero_smul]
    ext s t
    simp [Matrix.vecMulVec_apply]
  have hRank : A.rank = 1 := by
    apply le_antisymm (Matrix.rank_vecMulVec_le _ _)
    apply rank_pos_of_nonzero_entry (i := i) (j := i)
    simpa [A, w, v, Matrix.vecMulVec_apply, hij, Ne.symm hij] using ha
  have hA : A ∈ W := AddSubgroup.subset_closure ⟨htr, hRank, hSq⟩
  have hExpand : A = (single i i a + single i j a) - (single j i a + single j j a) := by
    simp only [A, w, v, sub_vecMulVec, vecMulVec_add, ← single_as_vecMulVec]
    abel
  rw [hExpand] at hA
  have h := AddSubgroup.add_mem W (AddSubgroup.sub_mem W hA (single_mem_root_span hij a))
    (single_mem_root_span (Ne.symm hij) a)
  convert h using 1
  abel

theorem traceZeroMatrixRoots_additive_span433 [Nonempty I] :
    W = (LinearMap.ker (Matrix.traceLinearMap I k k)).toAddSubgroup := by
  apply le_antisymm
  · exact (AddSubgroup.closure_le (LinearMap.ker (Matrix.traceLinearMap I k k)).toAddSubgroup).mpr
      fun _ hX => hX.1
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
          exact diagonal_difference_mem_root_span i base a
        · rw [trace_single_eq_of_ne _ _ _ hij, Matrix.single_zero, sub_zero]
          exact single_mem_root_span hij a
    have ht : A.trace = 0 := hA
    simpa only [ht, Matrix.single_zero, sub_zero] using hm A

#print axioms traceZeroMatrixRoots_additive_span433

end LiftingAudit
