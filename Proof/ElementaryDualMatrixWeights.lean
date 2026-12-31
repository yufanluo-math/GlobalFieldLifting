module

public import ElementaryDualRootDetection

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryDualMatrixWeights

open Matrix ElementaryRootConjugation ElementaryDualRootDetection
open scoped BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "Word" => List (TransvectionStruct I R)

/-- The matrix-unit basis gives actual entry weights for a linear
functional on the full matrix space. -/
theorem weighted_eval_of_linear (f : Mat →ₗ[R] R) (A : Mat) :
    weightedMatrixEntries (fun i j => f (single i j 1)) A = f A := by
  change (∑ i, ∑ j, f (single i j 1) * A i j) = f A
  conv_rhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = f (A i j • (single i j 1 : Mat)) := by rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- Extend the functional to full matrices through the trace-zero
projection and take its coefficients on the matrix-unit basis. -/
def dualWeights (a : I) (ℓ : traceZero I R →ₗ[R] R) : Mat :=
  fun i j => ℓ (traceZeroProjection a (single i j 1))

theorem weighted_eq_dual (a : I) (ℓ : traceZero I R →ₗ[R] R) (X : traceZero I R) :
    weightedMatrixEntries (dualWeights a ℓ) X.1 = ℓ X := by
  have h := weighted_eval_of_linear (ℓ.comp (traceZeroProjection a)) X.1
  change weightedMatrixEntries (dualWeights a ℓ) X.1 = ℓ (traceZeroProjection a X.1) at h
  rwa [traceZeroProjection_fix] at h

/-- The existing elementary-word path can use the genuine dual
evaluation without replacing the trace-zero module. -/
theorem exists_elementary_weighted_dual_test {a b : I} (hab : a ≠ b)
    (ℓ : traceZero I R →ₗ[R] R) (hℓ : ℓ ≠ 0) :
    ∃ U : Word, weightedMatrixEntries (dualWeights a ℓ)
      (conjugateMatrix (scaledElementaryWord U 1) (single a b 1)) ≠ 0 := by
  obtain ⟨U, hU⟩ := exists_elementary_dual_test hab ℓ hℓ
  refine ⟨U, ?_⟩
  rw [scaledElementaryWord_one]
  change weightedMatrixEntries (dualWeights a ℓ) (conjugateMatrix (word U) (single a b 1)) ≠ 0
  have hz : (conjugateMatrix (word U) (single a b 1) : Mat) ∈ traceZero I R := by
    apply LinearMap.mem_ker.mpr
    change (conjugateMatrix (word U) (single a b 1) : Mat).trace = 0
    rw [trace_conjugate, Matrix.trace_single_eq_of_ne _ _ _ hab]
  rw [show weightedMatrixEntries (dualWeights a ℓ) (conjugateMatrix (word U) (single a b 1)) =
      ℓ ⟨_, hz⟩ from weighted_eq_dual a ℓ ⟨_, hz⟩]
  exact hU

#print axioms weighted_eval_of_linear
#print axioms weighted_eq_dual
#print axioms exists_elementary_weighted_dual_test

end LiftingAudit.ElementaryDualMatrixWeights
