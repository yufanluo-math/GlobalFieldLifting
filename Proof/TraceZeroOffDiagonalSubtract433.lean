module

public import TraceZeroOffDiagonalWeightedNormalForm433

@[expose] public section


/-! Subtract the common commutator from the original map and retain
its root tangency and its values on the original elementary roots. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

def traceZeroBracketLinearInFirst433 (A : Mat) : sl →ₗ[k] Q where
  toFun X := q (B[(X : Mat), A])
  map_add' X Y := by
    change q (B[(X : Mat) + (Y : Mat), A]) = q (B[(X : Mat), A]) + q (B[(Y : Mat), A])
    rw [traceZeroBracket_addFirst433, map_add]
  map_smul' t X := by
    change q (B[t • (X : Mat), A]) = t • q (B[(X : Mat), A])
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul]

theorem traceZeroSubtractOffDiagonal433 (T : sl →ₗ[k] Q) (t₀ : k) (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) :
    ∃ (A : Mat) (b : I → I → k),
      (∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
        (T - traceZeroBracketLinearInFirst433 A) X ∈
          (traceZeroScalarQuotientBracket (X : Mat)).range) ∧
      (∀ i j : I, ∀ hij : i ≠ j,
        (T - traceZeroBracketLinearInFirst433 A) (traceZeroElementaryMatrix433 i j hij) =
          q (b i j • E[i, j])) := by
  obtain ⟨A, _, hA⟩ := traceZeroOffDiagonalWeightedNormalForm433 T t₀ ht0 ht1 hT
  have hValues (i j : I) : ∃ b : k, ∀ hij : i ≠ j,
      (T - traceZeroBracketLinearInFirst433 A) (traceZeroElementaryMatrix433 i j hij) =
        q (b • E[i, j]) := by
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · obtain ⟨b, hb⟩ := hA i j hij
      refine ⟨b, ?_⟩
      intro h
      change T (traceZeroElementaryMatrix433 i j hij) - q (B[E[i, j], A]) = q (b • E[i, j])
      rw [hb, map_add, add_sub_cancel_left]
  choose b hb using hValues
  refine ⟨A, b, ?_, hb⟩
  intro X hX
  change T X - q (B[(X : Mat), A]) ∈ (traceZeroScalarQuotientBracket (X : Mat)).range
  exact Submodule.sub_mem _ (hT X hX) ⟨q A, rfl⟩

#print axioms traceZeroBracketLinearInFirst433
#print axioms traceZeroSubtractOffDiagonal433

end LiftingAudit
