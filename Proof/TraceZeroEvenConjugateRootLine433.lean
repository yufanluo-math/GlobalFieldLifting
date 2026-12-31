module

public import TraceZeroEvenElementaryRootLine433
public import TraceZeroFrameConjugation433

@[expose] public section


/-! Transport the actual semilinear tangent map through a frame change
and carry its elementary root-line conclusion back to the original frame. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)

omit [Fintype k] in
theorem traceZeroFrame_tangentTransport433 (τ : k →+* k) (B : sl →ₛₗ[τ] Q)
    (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1) :
    ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      traceZeroFrameQuotMap433 R L hRL (B (traceZeroFrameTraceMap433 L R hRL X)) ∈
        (traceZeroScalarQuotientBracket (X : Mat)).range := by
  intro X hX
  let Y := traceZeroFrameTraceMap433 L R hRL X
  have hY : (Y : Mat) ∈ traceZeroMatrixRoots I k := traceZeroFrame_root433 L R hRL (X : Mat) hX
  obtain ⟨A, hA⟩ := hB Y hY
  refine ⟨traceZeroFrameQuotMap433 R L hRL A, ?_⟩
  have hc := traceZeroFrame_quot_bracket433 R L hRL hLR (Y : Mat) A
  rw [hA] at hc
  have hr : R * (Y : Mat) * L = X :=
    congrArg (fun Z : sl => (Z : Mat)) (traceZeroFrame_trace_cancel433 L R hLR hRL X)
  rw [hr] at hc
  exact hc.symm

theorem traceZeroEvenConjugateRootLine433 {m : ℕ}
    (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0) (hm : 2 ≤ m)
    (hcard : m + 2 < Fintype.card k) (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1) (i j : I) (hij : i ≠ j) :
    ∃ a : k, B (traceZeroFrameTraceMap433 L R hRL (traceZeroElementaryMatrix433 i j hij)) =
      a • q (L * Matrix.single i j 1 * R) := by
  let B' : sl →ₛₗ[τ] Q := (traceZeroFrameQuotMap433 R L hRL).comp
    (B.comp (traceZeroFrameTraceMap433 L R hRL))
  have hB' : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B' X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range :=
    traceZeroFrame_tangentTransport433 τ B hB L R hLR hRL
  obtain ⟨a, ha⟩ := traceZeroEvenElementaryRootLine433 hn h₂ hm hcard τ hτ B' hB' i j hij
  refine ⟨a, ?_⟩
  have hc := congrArg (traceZeroFrameQuotMap433 L R hLR) ha
  rw [map_smul] at hc
  change traceZeroFrameQuotMap433 L R hLR (traceZeroFrameQuotMap433 R L hRL
    (B (traceZeroFrameTraceMap433 L R hRL (traceZeroElementaryMatrix433 i j hij)))) =
      a • q (L * Matrix.single i j 1 * R) at hc
  rw [traceZeroFrame_quot_cancel433] at hc
  exact hc

#print axioms traceZeroFrame_tangentTransport433
#print axioms traceZeroEvenConjugateRootLine433

end LiftingAudit
