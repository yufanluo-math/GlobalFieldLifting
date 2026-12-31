module

public import ElementaryRootJointTests
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryTraceDualQuotient

open Matrix ElementaryDualRootDetection ElementaryDualMatrixWeights
open ElementaryRootJointTests ElementaryPrimalTraceDetection

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "T" => traceZero I R

omit [DecidableEq I] in
private theorem weightFunctional_transpose (D : Mat) (X : T) :
    weightFunctional Dᵀ X = (X.1 * D).trace := by
  rw [weightFunctional_apply, weighted_transpose_eq_trace]

/-- Restrict the matrix-trace pairing to the actual trace-zero lattice. -/
def traceDual : Mat →ₗ[R] (T →ₗ[R] R) where
  toFun D := weightFunctional Dᵀ
  map_add' B D := LinearMap.ext fun X => by
    simp only [weightFunctional_transpose, LinearMap.add_apply, mul_add, Matrix.trace_add]
  map_smul' c D := LinearMap.ext fun X => by
    simp only [RingHom.id_apply, LinearMap.smul_apply, weightFunctional_transpose, Matrix.mul_smul,
      Matrix.trace_smul]

theorem traceDual_apply (D : Mat) (X : T) : traceDual D X = (X.1 * D).trace :=
  weightFunctional_transpose D X

theorem traceDual_surjective (a : I) :
    Function.Surjective (traceDual : Mat →ₗ[R] (T →ₗ[R] R)) := by
  intro ℓ
  refine ⟨(dualWeights a ℓ)ᵀ, LinearMap.ext fun X => ?_⟩
  change weightFunctional (dualWeights a ℓ)ᵀᵀ X = ℓ X
  rw [Matrix.transpose_transpose, weightFunctional_apply, weighted_eq_dual]

theorem ker_traceDual (a : I) :
    (traceDual : Mat →ₗ[R] (T →ₗ[R] R)).ker = Submodule.span R {1} := by
  ext D
  constructor
  · intro hD
    have h (X : T) : (X.1 * D).trace = 0 := by
      rw [← traceDual_apply, LinearMap.mem_ker.mp hD, LinearMap.zero_apply]
    refine Submodule.mem_span_singleton.mpr ⟨D a a, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      let X : T := ⟨single i i 1 - single a a 1, LinearMap.mem_ker.mpr (by
        change (single i i 1 - single a a 1 : Mat).trace = 0
        rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self])⟩
      have hi := h X
      change ((single i i 1 - single a a 1) * D).trace = 0 at hi
      rw [sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
        one_smul, one_smul, sub_eq_zero] at hi
      simpa [Matrix.smul_apply, Matrix.one_apply] using hi.symm
    · let X : T := ⟨single j i 1, LinearMap.mem_ker.mpr
        (Matrix.trace_single_eq_of_ne _ _ _ fun e => hij e.symm)⟩
      have hz := h X
      change (single j i 1 * D).trace = 0 at hz
      rw [Matrix.trace_single_mul, one_smul] at hz
      rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hz]
  · intro hD
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hD
    apply LinearMap.mem_ker.mpr
    ext X
    change traceDual (c • 1 : Mat) X = 0
    rw [traceDual_apply, Matrix.mul_smul, mul_one, Matrix.trace_smul,
      (show X.1.trace = 0 from LinearMap.mem_ker.mp X.2), smul_zero]

set_option maxHeartbeats 800000 in
/-- The matrix-trace pairing induces the manuscript's integral dual
identification over every commutative ring. -/
def quotientScalarsEquivTraceDual (a : I) :
    (Mat ⧸ Submodule.span R {(1 : Mat)}) ≃ₗ[R] (T →ₗ[R] R) := by
  let f : Mat →ₗ[R] (T →ₗ[R] R) := traceDual
  let S : Submodule R Mat := Submodule.span R {(1 : Mat)}
  have hS : S = f.ker := (ker_traceDual (R := R) a).symm
  have hf : Function.Surjective f := traceDual_surjective (R := R) a
  exact (Submodule.quotEquivOfEq S f.ker hS).trans (f.quotKerEquivOfSurjective hf)

theorem quotientScalarsEquivTraceDual_apply (a : I) (D : Mat) (X : T) :
    quotientScalarsEquivTraceDual (R := R) a (Submodule.Quotient.mk D) X = (X.1 * D).trace :=
  traceDual_apply D X

#print axioms ker_traceDual
#print axioms quotientScalarsEquivTraceDual_apply

end LiftingAudit.ElementaryTraceDualQuotient
