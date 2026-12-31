module

public import TraceZeroOffDiagonalNormalForm433
public import TraceZeroWeightedPencil433

@[expose] public section


/-! The off-diagonal normalization on the original trace-zero module,
including the case where the rank is three in characteristic three. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 750000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroWeightedBracketWitness433 (X Y U V : Mat) (t : k)
    (h : q (B[X, U] + t • B[Y, V]) ∈ (traceZeroScalarQuotientBracket (X + t • Y)).range) :
    ∃ W : Mat, ∃ c : k, B[X, U] + t • B[Y, V] =
      B[X, W] + t • B[Y, W] + c • (1 : Mat) := by
  obtain ⟨W, c, hW⟩ := traceZeroQuotientBracket_lift433 _ _ h
  have hs : B[t • Y, W] = t • B[Y, W] := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [traceZeroBracket_addFirst433, hs] at hW
  exact ⟨W, c, hW⟩

theorem traceZeroOffDiagonalWeightedNormalForm433 (T : sl →ₗ[k] Q)
    (t₀ : k) (ht0 : t₀ ≠ 0) (ht1 : t₀ ≠ 1)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) :
    ∃ A : Mat, (∀ i : I, A i i = 0) ∧ ∀ (i j : I) (hij : i ≠ j),
      ∃ b : k, T (traceZeroElementaryMatrix433 i j hij) = q (B[E[i, j], A] + b • E[i, j]) := by
  have hRep (i j : I) (hij : i ≠ j) : ∃ U : Mat,
      T (traceZeroElementaryMatrix433 i j hij) = q (B[E[i, j], U]) := by
    obtain ⟨Z, hZ⟩ := hT (traceZeroElementaryMatrix433 i j hij) (traceZeroElementaryMatrix_is_root433 i j hij)
    obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) Z
    exact ⟨U, hZ.symm⟩
  choose U hU using hRep
  let A : Mat := fun a b => if h : b ≠ a then U b a h a b else 0
  refine ⟨A, (fun i => dif_neg (not_not_intro rfl)), ?_⟩
  intro i j hij
  rw [hU i j hij]
  have hj : U i j hij j i = A j i := by simp only [A, dif_pos hij]
  have hRow (r : I) (hri : r ≠ i) (hrj : r ≠ j) :
      (B[E[i, j], U i j hij]) i r = A j r := by
    have hs (t : k) : ∃ W : Mat, ∃ c : k, B[E[i, j], U i j hij] + t • B[E[r, j], U r j hrj] =
        B[E[i, j], W] + t • B[E[r, j], W] + c • (1 : Mat) := by
      have ht := hT (traceZeroElementaryMatrix433 i j hij + t • traceZeroElementaryMatrix433 r j hrj)
        (traceZeroWeightedSameColumnRoot433 hij hri.symm hrj t)
      rw [map_add, map_smul, hU i j hij, hU r j hrj, ← map_smul, ← map_add] at ht
      exact traceZeroWeightedBracketWitness433 _ _ _ _ _ ht
    have hv := traceZeroWeightedSameColumn_entry433 hij hri.symm hrj t₀ 1 ht0 one_ne_zero ht1 _ _ hs
    rw [traceZeroBracketUnit_entry_row433 _ hrj, hv]
    simp only [A, dif_pos hrj]
  have hCol (r : I) (hri : r ≠ i) (hrj : r ≠ j) :
      (B[E[i, j], U i j hij]) r j = -(A r i) := by
    have hs (t : k) : ∃ W : Mat, ∃ c : k, B[E[i, j], U i j hij] + t • B[E[i, r], U i r hri.symm] =
        B[E[i, j], W] + t • B[E[i, r], W] + c • (1 : Mat) := by
      have ht := hT (traceZeroElementaryMatrix433 i j hij + t • traceZeroElementaryMatrix433 i r hri.symm)
        (traceZeroWeightedSameRowRoot433 hij hri.symm hrj.symm t)
      rw [map_add, map_smul, hU i j hij, hU i r hri.symm, ← map_smul, ← map_add] at ht
      exact traceZeroWeightedBracketWitness433 _ _ _ _ _ ht
    have hv := traceZeroWeightedSameRow_entry433 hij hri.symm hrj.symm t₀ 1 ht0 one_ne_zero ht1 _ _ hs
    rw [traceZeroBracketUnit_entry_column433 _ hri, hv]
    simp only [A, dif_pos hri.symm]
  obtain ⟨c, hc⟩ := traceZeroBracketUnit_reconstruct433 hij _ A hj hRow hCol
  exact ⟨c, congrArg q hc⟩

#print axioms traceZeroWeightedBracketWitness433
#print axioms traceZeroOffDiagonalWeightedNormalForm433

end LiftingAudit
