module

public import ElementaryRootSeedTests
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryRootJointTests

open Matrix ElementaryRootConjugation ElementaryDualRootDetection ElementaryDualMatrixWeights
open ElementaryPrimalTraceDetection ElementaryRootSeedTests
open scoped BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "SL" => SpecialLinearGroup I R

/-- The actual conjugate of the root, bundled in the trace-zero lattice. -/
def conjugateRoot {a b : I} (hab : a ≠ b) (g : SL) : traceZero I R :=
  ⟨conjugateMatrix g (single a b 1), LinearMap.mem_ker.mpr (by
    change (conjugateMatrix g (single a b 1) : Mat).trace = 0
    rw [trace_conjugate, Matrix.trace_single_eq_of_ne _ _ _ hab])⟩

/-- Applying the two separate elementary witnesses to the existing
polynomial path gives one actual integral special-linear frame. -/
theorem exists_joint_root_tests [IsDomain R] [CharZero R] {a b : I} (hab : a ≠ b)
    (X : traceZero I R) (hX : X ≠ 0) (ℓ : traceZero I R →ₗ[R] R) (hℓ : ℓ ≠ 0) :
    ∃ g : SL, (conjugateMatrix g (manuscriptPrimalSeed a b) * X.1).trace ≠ 0 ∧
      ℓ (conjugateRoot hab g) ≠ 0 := by
  obtain ⟨U₀, U₁, hu₀, hu₁⟩ := manuscript_root_test_witnesses hab X hX ℓ hℓ
  obtain ⟨g, h₀, h₁⟩ := exists_simultaneous_elementary_root_tests
    (manuscriptPrimalSeed a b) (single a b 1) X.1ᵀ (dualWeights a ℓ) U₀ U₁ hu₀ hu₁
  rw [weighted_transpose_eq_trace] at h₀
  change weightedMatrixEntries (dualWeights a ℓ) (conjugateRoot hab g).1 ≠ 0 at h₁
  rw [weighted_eq_dual] at h₁
  exact ⟨g, h₀, h₁⟩

/-- Matrix-entry weighting, as a linear functional on all matrices. -/
def weightedLinear (B : Mat) : Mat →ₗ[R] R :=
  ∑ i, ∑ j, B i j • Matrix.entryLinearMap R R i j

omit [DecidableEq I] in
theorem weightedLinear_apply (B X : Mat) : weightedLinear B X = weightedMatrixEntries B X := by
  simp [weightedLinear, weightedMatrixEntries, LinearMap.sum_apply, smul_eq_mul]

theorem weightedLinear_single (B : Mat) (i j : I) (t : R) :
    weightedLinear B (single i j t) = B i j * t := by
  rw [weightedLinear_apply]
  simp [weightedMatrixEntries, Matrix.single, mul_ite, ite_and]

/-- Restrict an entry-weight matrix to the trace-zero lattice. -/
def weightFunctional (B : Mat) : traceZero I R →ₗ[R] R :=
  (weightedLinear B).comp (traceZero I R).subtype

omit [DecidableEq I] in
theorem weightFunctional_apply (B : Mat) (X : traceZero I R) :
    weightFunctional B X = weightedMatrixEntries B X.1 := weightedLinear_apply B X.1

/-- Weight matrices in the indicated zero diagonal slice are the
actual coordinates of the trace-zero dual. -/
theorem dualWeights_weightFunctional (a : I) (B : Mat) (hB : B a a = 0) :
    dualWeights a (weightFunctional B) = B := by
  ext i j
  change weightedLinear B (single i j 1 - single a a (single i j 1 : Mat).trace) = B i j
  rw [map_sub, weightedLinear_single, weightedLinear_single, hB, zero_mul, sub_zero, mul_one]

theorem dualWeights_reference_zero (a : I) (ℓ : traceZero I R →ₗ[R] R) :
    dualWeights a ℓ a a = 0 := by
  have h : traceZeroProjection a (single a a 1 : Mat) = 0 := by
    apply Subtype.ext
    change (single a a 1 : Mat) - single a a (single a a 1 : Mat).trace = 0
    rw [Matrix.trace_single_eq_same, sub_self]
  change ℓ (traceZeroProjection a (single a a 1 : Mat)) = 0
  rw [h, map_zero]

#print axioms exists_joint_root_tests
#print axioms dualWeights_weightFunctional
#print axioms dualWeights_reference_zero

end LiftingAudit.ElementaryRootJointTests
