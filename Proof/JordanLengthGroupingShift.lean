module

public import JordanBlockLengthGrouping

@[expose] public section


noncomputable section
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 700000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet

variable (R : Type*) [CommRing R]
variable {B : Type*} [Fintype B] [DecidableEq B]
variable {n : ℕ} (len : B → ℕ)

private theorem shiftMatrix_regrouped_apply (x y : Index (jordanMultiplicity (n := n) len)) :
    shiftMatrix (R := R) 1 x y =
      if regroupedOriginalBlock len x = regroupedOriginalBlock len y ∧ x.1.2.val = y.1.2.val + 1
        then 1 else 0 := by
  classical
  rcases y with ⟨⟨j,b⟩,v⟩
  unfold shiftMatrix
  change (if (if h : b.val + 1 < j.val + 1 then
    some (⟨⟨j,⟨b.val+1,h⟩⟩,v⟩ : Index (jordanMultiplicity len)) else none) = some x then 1 else 0) = _
  by_cases hb : b.val + 1 < j.val + 1
  · let y' : Index (jordanMultiplicity len) := ⟨⟨j,⟨b.val+1,hb⟩⟩,v⟩
    have hiff : y' = x ↔
        regroupedOriginalBlock len x = regroupedOriginalBlock len ⟨⟨j,b⟩,v⟩ ∧
        x.1.2.val = b.val + 1 := by
      constructor
      · intro h
        rw [← h]
        exact ⟨rfl,rfl⟩
      · rintro ⟨h₁,h₂⟩
        exact eq_of_regrouped_block_and_exponent len h₁.symm h₂.symm
    simp only [dif_pos hb, Option.some.injEq]
    change (if y' = x then (1 : R) else 0) = _
    simp only [hiff]
  · simp only [dif_neg hb, reduceCtorEq, if_false]
    rw [if_neg]
    rintro ⟨h₁,h₂⟩
    have hsize : x.1.1.val + 1 = j.val + 1 :=
      (regroupedOriginalBlock_length len x).symm.trans
        ((congrArg len h₁).trans (regroupedOriginalBlock_length len ⟨⟨j,b⟩,v⟩))
    exact hb (h₂.symm.trans_lt (x.1.2.isLt.trans_eq hsize))

variable [Nontrivial R]

/-- The simultaneous regrouping by length and copy preserves the actual
monomial shift on every originally chosen block. -/
theorem jordanBlockLengthGrouping_shift (hlen : ∀ b, len b ≤ n) :
    let e := jordanBlockLengthGrouping len hlen
    Matrix.reindex e e (Matrix.blockDiagonal' (fun b =>
      Algebra.leftMulMatrix (truncatedMonomialBasis R (len b)) (truncatedRoot R (len b)))) =
      shiftMatrix (m := jordanMultiplicity len) 1 := by
  let e := jordanBlockLengthGrouping len hlen
  ext i j
  obtain ⟨x,rfl⟩ := e.surjective i
  obtain ⟨y,rfl⟩ := e.surjective j
  rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rw [shiftMatrix_regrouped_apply R len, jordanBlockLengthGrouping_originalBlock,
    jordanBlockLengthGrouping_originalBlock, jordanBlockLengthGrouping_exponent, jordanBlockLengthGrouping_exponent]
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, truncatedRootMatrix_apply]
    simp
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, if_neg]
    exact fun h => hij h.1

#print axioms jordanBlockLengthGrouping_shift

end LiftingCharZero.TameJordan
