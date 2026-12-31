module

public import TraceZeroPencilCoefficientCoherence433
public import TraceZeroPencilMatrixCoordinates433

@[expose] public section


/-! A root-tangent linear map has a single common off-diagonal
commutator witness, after which every elementary root is an eigenline. -/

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

theorem traceZeroBracketUnit_reconstruct433 {i j : I} (hij : i ≠ j) (U A : Mat)
    (hd : U j i = A j i)
    (hr : ∀ b : I, b ≠ i → b ≠ j → (B[E[i, j], U]) i b = A j b)
    (hc : ∀ a : I, a ≠ i → a ≠ j → (B[E[i, j], U]) a j = -(A a i)) :
    ∃ t : k, B[E[i, j], U] = B[E[i, j], A] + t • E[i, j] := by
  let c := (U j j - U i i) - (A j j - A i i)
  refine ⟨c, ?_⟩
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply_same, traceZeroBracketUnit_entry_corner433,
        traceZeroBracketUnit_entry_corner433, smul_eq_mul, mul_one]
      dsimp only [c]
      abel
    · have hz : (E[i, j]) i b = 0 := Matrix.single_apply_of_col_ne i i (Ne.symm hb) 1
      rw [Matrix.add_apply, Matrix.smul_apply, hz, smul_zero, add_zero, traceZeroBracketUnit_entry_row433 A hb]
      by_cases hbi : b = i
      · subst b
        rw [traceZeroBracketUnit_entry_row433 U hij, hd]
      · exact hr b hbi hb
  · by_cases hb : b = j
    · subst b
      have hz : (E[i, j]) a j = 0 := Matrix.single_apply_of_row_ne (Ne.symm ha) j j 1
      rw [Matrix.add_apply, Matrix.smul_apply, hz, smul_zero, add_zero, traceZeroBracketUnit_entry_column433 A ha]
      by_cases haj : a = j
      · subst a
        rw [traceZeroBracketUnit_entry_column433 U hij.symm, hd]
      · exact hc a ha haj
    · have hz : (E[i, j]) a b = 0 := Matrix.single_apply_of_row_ne (Ne.symm ha) j b 1
      rw [Matrix.add_apply, Matrix.smul_apply, hz, smul_zero, add_zero,
        traceZeroBracketUnit_entry_outside433 U ha hb, traceZeroBracketUnit_entry_outside433 A ha hb]

theorem traceZeroOffDiagonalNormalForm433 (T : sl →ₗ[k] Q)
    (hn : 4 ≤ Fintype.card I ∨ (Fintype.card I : k) ≠ 0)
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
  have hOutside (r : I) (hir : i ≠ r) (hjr : j ≠ r) :
      (∃ s : I, s ≠ i ∧ s ≠ j ∧ s ≠ r) ∨ (Fintype.card I : k) ≠ 0 := by
    rcases hn with ha | ha
    · exact Or.inl (matrix_exists_fourth_index433 ha hij hir hjr)
    · exact Or.inr ha
  have hRow (r : I) (hri : r ≠ i) (hrj : r ≠ j) :
      (B[E[i, j], U i j hij]) i r = A j r := by
    have ht := hT (traceZeroElementaryMatrix433 i j hij + traceZeroElementaryMatrix433 r j hrj)
      (traceZeroSameColumnRoot433 hij hri.symm hrj)
    rw [map_add, hU i j hij, hU r j hrj, ← map_add] at ht
    have hb : q (B[E[i, j], U i j hij] + B[E[r, j], U r j hrj]) ∈
        (traceZeroScalarQuotientBracket (E[i, j] + E[r, j])).range := ht
    have hs : (∃ s : I, ∀ L : Mat, (B[E[i, j], L]) s s = 0 ∧
          (B[E[r, j], L]) s s = 0) ∨ (Fintype.card I : k) ≠ 0 := by
      rcases hOutside r hri.symm hrj.symm with ⟨s, hsi, hsj, hsr⟩ | hdim
      · exact Or.inl ⟨s, fun L => ⟨traceZeroBracketUnit_entry_outside433 L hsi hsj,
          traceZeroBracketUnit_entry_outside433 L hsr hsj⟩⟩
      · exact Or.inr hdim
    obtain ⟨W, hW⟩ := traceZeroPencilActualWitness433 _ _ _ _ hs hb
    rw [traceZeroSameColumnPencil_entry433 hri.symm hrj _ _ W hW, traceZeroBracketUnit_entry_row433 _ hrj]
    simp only [A, dif_pos hrj]
  have hCol (r : I) (hri : r ≠ i) (hrj : r ≠ j) :
      (B[E[i, j], U i j hij]) r j = -(A r i) := by
    have ht := hT (traceZeroElementaryMatrix433 i j hij + traceZeroElementaryMatrix433 i r hri.symm)
      (traceZeroSameRowRoot433 hij hri.symm hrj.symm)
    rw [map_add, hU i j hij, hU i r hri.symm, ← map_add] at ht
    have hb : q (B[E[i, j], U i j hij] + B[E[i, r], U i r hri.symm]) ∈
        (traceZeroScalarQuotientBracket (E[i, j] + E[i, r])).range := ht
    have hs : (∃ s : I, ∀ L : Mat, (B[E[i, j], L]) s s = 0 ∧
          (B[E[i, r], L]) s s = 0) ∨ (Fintype.card I : k) ≠ 0 := by
      rcases hOutside r hri.symm hrj.symm with ⟨s, hsi, hsj, hsr⟩ | hdim
      · exact Or.inl ⟨s, fun L => ⟨traceZeroBracketUnit_entry_outside433 L hsi hsj,
          traceZeroBracketUnit_entry_outside433 L hsi hsr⟩⟩
      · exact Or.inr hdim
    obtain ⟨W, hW⟩ := traceZeroPencilActualWitness433 _ _ _ _ hs hb
    rw [traceZeroSameRowPencil_entry433 hri.symm hrj.symm _ _ W hW,
      traceZeroBracketUnit_entry_row433 _ hri.symm]
    simp only [A, dif_pos hri.symm]
  obtain ⟨c, hc⟩ := traceZeroBracketUnit_reconstruct433 hij _ A hj hRow hCol
  exact ⟨c, congrArg q hc⟩

#print axioms traceZeroBracketUnit_reconstruct433
#print axioms traceZeroOffDiagonalNormalForm433

end LiftingAudit
