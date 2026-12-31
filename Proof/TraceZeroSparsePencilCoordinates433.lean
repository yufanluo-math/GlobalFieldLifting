module

public import TraceZeroScalarBracketCentralizer433

@[expose] public section


/-! Actual sparse matrix commutator coordinates and scalar detection. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroBracketUnit_entry_outside433 (A : Mat) {i j a b : I} (hai : a ≠ i) (hbj : b ≠ j) :
    (B[E[i, j], A]) a b = 0 := by
  rw [Matrix.sub_apply, Matrix.single_mul_apply_of_ne 1 i j a b hai,
    Matrix.mul_single_apply_of_ne 1 i j a b hbj, sub_self]

theorem traceZeroBracketUnit_entry_row433 (A : Mat) {i j b : I} (hbj : b ≠ j) :
    (B[E[i, j], A]) i b = A j b := by
  rw [Matrix.sub_apply, Matrix.single_mul_apply_same, one_mul,
    Matrix.mul_single_apply_of_ne 1 i j i b hbj, sub_zero]

theorem traceZeroBracketUnit_entry_column433 (A : Mat) {i j a : I} (hai : a ≠ i) :
    (B[E[i, j], A]) a j = -(A a i) := by
  rw [Matrix.sub_apply, Matrix.single_mul_apply_of_ne 1 i j a j hai,
    Matrix.mul_single_apply_same, mul_one, zero_sub]

theorem traceZeroBracketUnit_entry_corner433 (A : Mat) (i j : I) :
    (B[E[i, j], A]) i j = A j j - A i i := by
  rw [Matrix.sub_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, one_mul, mul_one]

theorem matrix_exists_fourth_index433 (h : 4 ≤ Fintype.card I) {i j r : I} (hij : i ≠ j)
    (hir : i ≠ r) (hjr : j ≠ r) : ∃ s : I, s ≠ i ∧ s ≠ j ∧ s ≠ r := by
  by_contra hno
  have hsub : (Finset.univ : Finset I) ⊆ ({i, j, r} : Finset I) := by
    intro a _
    by_contra hn
    have hai : a ≠ i := fun h => hn (Finset.mem_insert.mpr (Or.inl h))
    have haj : a ≠ j := fun h =>
      hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
    have har : a ≠ r := fun h =>
      hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))))
    exact hno ⟨a, hai, haj, har⟩
  have hi : i ∉ ({j, r} : Finset I) := by simp [hij, hir]
  have hcard : Fintype.card I ≤ 3 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_insert_of_notMem hi, Finset.card_pair hjr] at hle
    exact hle
  omega

theorem traceZeroMatrixScalarCorrection_zero433 (A : Mat) (a : k) (ha : A = a • (1 : Mat))
    (h : (∃ i : I, A i i = 0) ∨ (A.trace = 0 ∧ (Fintype.card I : k) ≠ 0)) : a = 0 := by
  rcases h with ⟨i, hi⟩ | ⟨ht, hn⟩
  · rw [ha, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hi
    exact hi
  · rw [ha, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at ht
    exact (mul_eq_zero.mp ht).resolve_right hn

#print axioms traceZeroBracketUnit_entry_outside433
#print axioms traceZeroBracketUnit_entry_row433
#print axioms traceZeroBracketUnit_entry_column433
#print axioms traceZeroBracketUnit_entry_corner433
#print axioms matrix_exists_fourth_index433
#print axioms traceZeroMatrixScalarCorrection_zero433

end LiftingAudit
