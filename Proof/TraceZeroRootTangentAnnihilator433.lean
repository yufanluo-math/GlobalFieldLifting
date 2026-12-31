module

public import TraceZeroOddShearCross433
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


/-! Under the original matrix-trace duality, the tangent bracket image
is the annihilator of the trace-zero centralizer. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

private def traceZeroRightBracket433 (N : sl) : sl →ₗ[k] sl where
  toFun X := traceZeroMatBracket433 X N
  map_add' X Y := by
    apply Subtype.ext
    change ((X : Mat) + (Y : Mat)) * (N : Mat) - (N : Mat) * ((X : Mat) + (Y : Mat)) =
      ((X : Mat) * (N : Mat) - (N : Mat) * (X : Mat)) +
        ((Y : Mat) * (N : Mat) - (N : Mat) * (Y : Mat))
    rw [add_mul, mul_add, add_sub_add_comm]
  map_smul' a X := by
    apply Subtype.ext
    change (a • (X : Mat)) * (N : Mat) - (N : Mat) * (a • (X : Mat)) =
      a • ((X : Mat) * (N : Mat) - (N : Mat) * (X : Mat))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]

private theorem traceZeroRightBracket_ker433 (N X : sl) :
    X ∈ (traceZeroRightBracket433 N).ker ↔ (X : Mat) * (N : Mat) = (N : Mat) * (X : Mat) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply sub_eq_zero.mp
    exact congrArg (fun A : sl => (A : Mat)) h
  · intro h
    apply Subtype.ext
    exact sub_eq_zero.mpr h

private theorem traceZeroRoot_dualBracket433 (i₀ : I) (N : sl) (A : Q) :
    quotientScalarsEquivTraceDual i₀ (traceZeroScalarQuotientBracket (N : Mat) A) =
      (traceZeroRightBracket433 N).dualMap (quotientScalarsEquivTraceDual i₀ A) := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) A
  ext X
  change quotientScalarsEquivTraceDual i₀
      (Submodule.Quotient.mk ((N : Mat) * A - A * (N : Mat))) X =
    quotientScalarsEquivTraceDual i₀ (Submodule.Quotient.mk A) (traceZeroMatBracket433 X N)
  simp only [quotientScalarsEquivTraceDual_apply, traceZeroMatBracket433, mul_sub, sub_mul,
    Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (X : Mat) A (N : Mat)]

theorem traceZeroRootTangentAnnihilator433 (i₀ : I) (N : sl) (qA : Q) :
    qA ∈ (traceZeroScalarQuotientBracket (N : Mat)).range ↔
      ∀ X : sl, (X : Mat) * (N : Mat) = (N : Mat) * (X : Mat) →
        quotientScalarsEquivTraceDual i₀ qA X = 0 := by
  let f := traceZeroRightBracket433 N
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  have hAnn : e qA ∈ f.dualMap.range ↔
      ∀ X : sl, (X : Mat) * (N : Mat) = (N : Mat) * (X : Mat) → e qA X = 0 := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    simp only [f, traceZeroRightBracket_ker433]
  constructor
  · rintro ⟨A, rfl⟩
    apply hAnn.mp
    exact ⟨e A, (traceZeroRoot_dualBracket433 i₀ N A).symm⟩
  · intro hz
    obtain ⟨l, hl⟩ := hAnn.mpr hz
    refine ⟨e.symm l, e.injective ?_⟩
    rw [traceZeroRoot_dualBracket433]
    change f.dualMap (e (e.symm l)) = e qA
    rw [LinearEquiv.apply_symm_apply]
    exact hl

#print axioms traceZeroRootTangentAnnihilator433

end LiftingAudit
