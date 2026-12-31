module

public import ElementaryPrimalTraceDetection
public import ElementaryDualMatrixWeights

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryRootSeedTests

open Matrix ElementaryRootConjugation ElementaryDualRootDetection
open ElementaryPrimalTraceDetection ElementaryDualMatrixWeights

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R] [CharZero R]

local notation "Mat" => Matrix I I R
local notation "Word" => List (TransvectionStruct I R)

/-- The primal matrix in the manuscript, with its different
rank-two convention. -/
def manuscriptPrimalSeed (a b : I) : Mat :=
  if Fintype.card I = 2 then single a a 1 else single a a 1 - single b b 1

/-- Separate integral elementary witnesses for the two literal
evaluations used by the simultaneous path theorem. -/
theorem manuscript_root_test_witnesses {a b : I} (hab : a ≠ b)
    (X : traceZero I R) (hX : X ≠ 0) (ℓ : traceZero I R →ₗ[R] R) (hℓ : ℓ ≠ 0) :
    ∃ U₀ U₁ : Word,
      weightedMatrixEntries X.1ᵀ
          (conjugateMatrix (scaledElementaryWord U₀ 1) (manuscriptPrimalSeed a b)) ≠ 0 ∧
      weightedMatrixEntries (dualWeights a ℓ)
          (conjugateMatrix (scaledElementaryWord U₁ 1) (single a b 1)) ≠ 0 := by
  have hX' : X.1 ≠ 0 := fun hx => hX (Subtype.ext hx)
  have htrace : X.1.trace = 0 := LinearMap.mem_ker.mp X.2
  have existsPrimal : ∃ U₀ : Word, (conjugateMatrix (word U₀) (manuscriptPrimalSeed a b) * X.1).trace ≠ 0 := by
    by_cases hn : Fintype.card I = 2
    · simpa only [manuscriptPrimalSeed, hn, if_true] using exists_elementary_primal_single hab X.1 hX'
    · simpa only [manuscriptPrimalSeed, hn, if_false] using exists_elementary_primal_difference hab X.1 htrace hX'
  obtain ⟨U₀, hu₀⟩ := existsPrimal
  obtain ⟨U₁, hu₁⟩ := exists_elementary_weighted_dual_test hab ℓ hℓ
  refine ⟨U₀, U₁, ?_, hu₁⟩
  rw [weighted_transpose_eq_trace, scaledElementaryWord_one]
  exact hu₀

#print axioms manuscript_root_test_witnesses

end LiftingAudit.ElementaryRootSeedTests
