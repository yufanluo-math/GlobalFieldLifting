module

public import TraceZeroTransvectionQuadratic433
public import TraceZeroRootAdditiveSpan433

@[expose] public section


/-! Conjugation by the actual square-zero transvection stays in the
original set of rank-one square-zero matrices. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k

theorem traceZeroTransvectionPreservesRoot433 (P N : Mat) (hP : P * P = 0)
    (hN : N ∈ traceZeroMatrixRoots I k) (t : k) :
    ((1 : Mat) + t • P) * N * (1 - t • P) ∈ traceZeroMatrixRoots I k := by
  let L := (1 : Mat) + t • P
  let R := (1 : Mat) - t • P
  let Y := L * N * R
  have hLR : L * R = 1 := matrixSquareZeroTransvectionInverse433 P hP t
  have hRL : R * L = 1 := by
    simpa only [L, R, neg_smul, sub_eq_add_neg, neg_neg] using matrixSquareZeroTransvectionInverse433 P hP (-t)
  have hRecover : R * Y * L = N := by
    calc
      _ = (R * L) * N * (R * L) := by simp only [Y, Matrix.mul_assoc]
      _ = N := by rw [hRL, one_mul, mul_one]
  have hRank : Y.rank = N.rank := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [← hRecover]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  change Y.trace = 0 ∧ Y.rank = 1 ∧ Y * Y = 0
  refine ⟨?_, hRank.trans hN.2.1, ?_⟩
  · change (L * N * R).trace = 0
    rw [Matrix.trace_mul_cycle, hRL, one_mul, hN.1]
  · calc
      _ = L * (N * ((R * L) * N)) * R := by simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [hRL, one_mul, hN.2.2, mul_zero, zero_mul]

#print axioms traceZeroTransvectionPreservesRoot433

end LiftingAudit
