module

public import ElementaryRootJointTests
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryPrimitiveCoordinates

open Matrix ElementaryDualRootDetection ElementaryDualMatrixWeights ElementaryRootJointTests

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R

/-- Some matrix coordinate survives reduction by the given ideal. -/
def primitiveCoordinates (J : Ideal R) (X : Mat) : Prop := ∃ i j, X i j ∉ J

omit [Fintype I] [DecidableEq I] in
theorem primitiveCoordinates_ne_zero {J : Ideal R} {X : Mat} (h : primitiveCoordinates J X) : X ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, h⟩ := h
  exact h J.zero_mem

omit [Fintype I] [DecidableEq I] in
private theorem scaled_matrix_of_forall_dvd (π : R) (X : Mat) (h : ∀ i j, π ∣ X i j) :
    ∃ Y : Mat, π • Y = X := by
  choose Y hY using h
  refine ⟨Y, ?_⟩
  ext i j
  exact (hY i j).symm

omit [Fintype I] [DecidableEq I] in
private theorem primitive_of_not_scaled {π : R} {X : Mat} (h : ¬ ∃ Y : Mat, π • Y = X) :
    primitiveCoordinates (Ideal.span {π}) X := by
  unfold primitiveCoordinates
  by_contra! hn
  apply h
  exact scaled_matrix_of_forall_dvd π X fun i j => Ideal.mem_span_singleton.mp (hn i j)

omit [DecidableEq I] in
/-- For a nonzero uniformizer, primitive trace-zero elements are
exactly those with a coordinate surviving reduction. In the reverse
direction, the divided matrix is again trace zero by cancellation. -/
theorem primitive_traceZero_iff [IsDomain R] {π : R} (hπ : π ≠ 0) (X : traceZero I R) :
    primitiveCoordinates (Ideal.span {π}) X.1 ↔ ¬ ∃ Y : traceZero I R, π • Y = X := by
  constructor
  · rintro ⟨i, j, hij⟩ ⟨Y, hY⟩
    apply hij
    refine Ideal.mem_span_singleton.mpr ⟨Y.1 i j, ?_⟩
    exact (congrArg (fun V : traceZero I R => V.1 i j) hY).symm
  · intro h
    apply primitive_of_not_scaled
    rintro ⟨Y, hY⟩
    have ht := congrArg Matrix.trace hY
    rw [Matrix.trace_smul, smul_eq_mul, (show X.1.trace = 0 from LinearMap.mem_ker.mp X.2)] at ht
    have hz : Y.trace = 0 := (mul_eq_zero.mp ht).resolve_left hπ
    exact h ⟨⟨Y, LinearMap.mem_ker.mpr hz⟩, Subtype.ext hY⟩

omit [DecidableEq I] in
private theorem weighted_smul_left (π : R) (B X : Mat) :
    weightedMatrixEntries (π • B) X = π * weightedMatrixEntries B X := by
  simp [weightedMatrixEntries, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Primitivity in the actual linear dual is equivalent to a surviving
coordinate in its canonical matrix of weights. -/
theorem primitive_dual_iff (π : R) (a : I) (ℓ : traceZero I R →ₗ[R] R) :
    primitiveCoordinates (Ideal.span {π}) (dualWeights a ℓ) ↔
      ¬ ∃ q : traceZero I R →ₗ[R] R, π • q = ℓ := by
  constructor
  · rintro ⟨i, j, hij⟩ ⟨q, rfl⟩
    exact hij (Ideal.mem_span_singleton.mpr ⟨dualWeights a q i j, rfl⟩)
  · intro h
    apply primitive_of_not_scaled
    rintro ⟨B, hB⟩
    apply h
    refine ⟨weightFunctional B, LinearMap.ext fun X => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, weightFunctional_apply, ← weighted_smul_left, hB, weighted_eq_dual]

#print axioms primitive_traceZero_iff
#print axioms primitive_dual_iff

end LiftingAudit.ElementaryPrimitiveCoordinates
