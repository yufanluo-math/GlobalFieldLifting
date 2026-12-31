module

public import TraceZeroTransvectionPreservesRoot433
public import TraceZeroScalarBracketCentralizer433

@[expose] public section


/-! A frame change acts on the trace-zero space and its actual dual
scalar quotient, and transports the full bracket image of a root. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)

def traceZeroFrameMatrixMap433 (L R : Mat) : Mat →ₗ[k] Mat :=
  (LinearMap.mulRight k R).comp (LinearMap.mulLeft k L)

theorem traceZeroFrame_mul433 (L R : Mat) (hRL : R * L = 1) (X Y : Mat) :
    L * (X * Y) * R = (L * X * R) * (L * Y * R) := by
  calc
    _ = L * (X * ((R * L) * Y)) * R := by rw [hRL, one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

def traceZeroFrameTraceMap433 (L R : Mat) (hRL : R * L = 1) : sl →ₗ[k] sl :=
  ((traceZeroFrameMatrixMap433 L R).comp (sl).subtype).codRestrict sl (fun X => by
    change (L * (X : Mat) * R).trace = 0
    rw [Matrix.trace_mul_cycle, hRL, Matrix.one_mul]
    exact X.property)

def traceZeroFrameQuotMap433 (L R : Mat) (hLR : L * R = 1) : Q →ₗ[k] Q := by
  apply (traceZeroScalarLine k I).mapQ (traceZeroScalarLine k I) (traceZeroFrameMatrixMap433 L R)
  apply Submodule.span_le.mpr
  rintro X rfl
  change L * 1 * R ∈ traceZeroScalarLine k I
  rw [Matrix.mul_one, hLR]
  exact Submodule.subset_span rfl

theorem traceZeroFrame_root433 (L R : Mat) (hRL : R * L = 1)
    (N : Mat) (hN : N ∈ traceZeroMatrixRoots I k) : L * N * R ∈ traceZeroMatrixRoots I k := by
  let Y := L * N * R
  have hRecover : R * Y * L = N := by
    calc
      _ = (R * L) * N * (R * L) := by simp only [Y, Matrix.mul_assoc]
      _ = N := by rw [hRL, Matrix.one_mul, Matrix.mul_one]
  have hRank : Y.rank = N.rank := by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · rw [← hRecover]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine ⟨?_, hRank.trans hN.2.1, ?_⟩
  · rw [Matrix.trace_mul_cycle, hRL, Matrix.one_mul, hN.1]
  · rw [← traceZeroFrame_mul433 L R hRL, hN.2.2, Matrix.mul_zero, Matrix.zero_mul]

theorem traceZeroFrame_trace_cancel433 (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1) (X : sl) :
    traceZeroFrameTraceMap433 R L hLR (traceZeroFrameTraceMap433 L R hRL X) = X := by
  apply Subtype.ext
  change R * (L * (X : Mat) * R) * L = X
  calc
    _ = (R * L) * (X : Mat) * (R * L) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRL, Matrix.one_mul, Matrix.mul_one]

theorem traceZeroFrame_quot_cancel433 (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1) (A : Q) :
    traceZeroFrameQuotMap433 R L hRL (traceZeroFrameQuotMap433 L R hLR A) = A := by
  obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) A
  change q (R * (L * X * R) * L) = q X
  congr 1
  calc
    _ = (R * L) * X * (R * L) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hRL, Matrix.one_mul, Matrix.mul_one]

theorem traceZeroFrame_quot_bracket433 (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1)
    (X : Mat) (A : Q) :
    traceZeroFrameQuotMap433 L R hLR (traceZeroScalarQuotientBracket X A) =
      traceZeroScalarQuotientBracket (L * X * R) (traceZeroFrameQuotMap433 L R hLR A) := by
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) A
  change q (L * (X * Z - Z * X) * R) = q ((L * X * R) * (L * Z * R) - (L * Z * R) * (L * X * R))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← traceZeroFrame_mul433 L R hRL, ← traceZeroFrame_mul433 L R hRL]

#print axioms traceZeroFrameTraceMap433
#print axioms traceZeroFrameQuotMap433
#print axioms traceZeroFrame_root433
#print axioms traceZeroFrame_trace_cancel433
#print axioms traceZeroFrame_quot_cancel433
#print axioms traceZeroFrame_quot_bracket433

end LiftingAudit
