module

public import TraceZeroSparsePencilCoordinates433

@[expose] public section


/-! Compatibility of the chosen off-diagonal representatives forced
by the two native root pencils. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

omit [DecidableEq I] in
theorem traceZeroBracket_addFirst433 (X Y A : Mat) : B[X + Y, A] = B[X, A] + B[Y, A] := by
  rw [Matrix.add_mul, Matrix.mul_add, add_sub_add_comm]

theorem traceZeroQuotientBracket_lift433 (X Z : Mat)
    (h : q Z ∈ (traceZeroScalarQuotientBracket X).range) :
    ∃ W : Mat, ∃ c : k, Z = B[X, W] + c • (1 : Mat) := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨W, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) y
  change q (B[X, W]) = q Z at hy
  have hZ : q (Z - B[X, W]) = 0 := by rw [map_sub, hy, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k I)).mp hZ)
  exact ⟨W, c, (sub_eq_iff_eq_add.mp hc.symm).trans (add_comm _ _)⟩

theorem traceZeroPencilActualWitness433 (X Y U V : Mat)
    (h₀ : (∃ i : I, ∀ A : Mat, (B[X, A]) i i = 0 ∧ (B[Y, A]) i i = 0) ∨ (Fintype.card I : k) ≠ 0)
    (h : q (B[X, U] + B[Y, V]) ∈ (traceZeroScalarQuotientBracket (X + Y)).range) :
    ∃ W : Mat, B[X, U] + B[Y, V] = B[X + Y, W] := by
  obtain ⟨W, c, hRep⟩ := traceZeroQuotientBracket_lift433 _ _ h
  let D := B[X, U] + B[Y, V] - B[X + Y, W]
  have hc : D = c • (1 : Mat) := by
    exact sub_eq_iff_eq_add.mpr (hRep.trans (add_comm _ _))
  have hcz : c = 0 := by
    apply traceZeroMatrixScalarCorrection_zero433 D c hc
    rcases h₀ with ⟨a, ha⟩ | hdim
    · refine Or.inl ⟨a, ?_⟩
      change (B[X, U] + B[Y, V] - B[X + Y, W]) a a = 0
      rw [traceZeroBracket_addFirst433, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply,
        (ha U).1, (ha V).2, (ha W).1, (ha W).2, add_zero, sub_self]
    · refine Or.inr ⟨?_, hdim⟩
      have ht (L K : Mat) : (B[L, K]).trace = 0 := by
        rw [Matrix.trace_sub, Matrix.trace_mul_comm L K, sub_self]
      change (B[X, U] + B[Y, V] - B[X + Y, W]).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_add, ht, ht, ht, add_zero, sub_self]
  exact ⟨W, by rw [hRep, hcz, zero_smul, add_zero]⟩

theorem traceZeroSameRowPencil_entry433 {i j r : I} (hir : i ≠ r) (hjr : j ≠ r)
    (U V W : Mat) (h : B[E[i, j], U] + B[E[i, r], V] = B[E[i, j] + E[i, r], W]) :
    (B[E[i, j], U]) r j = -((B[E[i, r], V]) i i) := by
  rw [traceZeroBracket_addFirst433] at h
  have hrj := congrArg (fun A : Mat => A r j) h
  have hrr := congrArg (fun A : Mat => A r r) h
  have ha : (B[E[i, j], U]) r j = -(W r i) := by
    simpa only [Matrix.add_apply, traceZeroBracketUnit_entry_column433 W hir.symm,
      traceZeroBracketUnit_entry_outside433 V hir.symm hjr,
      traceZeroBracketUnit_entry_outside433 W hir.symm hjr, add_zero] using hrj
  have hb : (B[E[i, r], V]) r r = -(W r i) := by
    simpa only [Matrix.add_apply, traceZeroBracketUnit_entry_outside433 U hir.symm hjr.symm,
      traceZeroBracketUnit_entry_outside433 W hir.symm hjr.symm,
      traceZeroBracketUnit_entry_column433 W hir.symm, zero_add] using hrr
  rw [ha, ← hb, traceZeroBracketUnit_entry_column433 V hir.symm, traceZeroBracketUnit_entry_row433 V hir]

theorem traceZeroSameColumnPencil_entry433 {i j r : I} (hir : i ≠ r) (hrj : r ≠ j)
    (U V W : Mat) (h : B[E[i, j], U] + B[E[r, j], V] = B[E[i, j] + E[r, j], W]) :
    (B[E[i, j], U]) i r = (B[E[r, j], V]) r r := by
  rw [traceZeroBracket_addFirst433] at h
  have hir' := congrArg (fun A : Mat => A i r) h
  have hrr := congrArg (fun A : Mat => A r r) h
  have ha : (B[E[i, j], U]) i r = W j r := by
    simpa only [Matrix.add_apply, traceZeroBracketUnit_entry_row433 W hrj,
      traceZeroBracketUnit_entry_outside433 V hir hrj,
      traceZeroBracketUnit_entry_outside433 W hir hrj, add_zero] using hir'
  have hb : (B[E[r, j], V]) r r = W j r := by
    simpa only [Matrix.add_apply, traceZeroBracketUnit_entry_outside433 U hir.symm hrj,
      traceZeroBracketUnit_entry_outside433 W hir.symm hrj,
      traceZeroBracketUnit_entry_row433 W hrj, zero_add] using hrr
  exact ha.trans hb.symm

#print axioms traceZeroBracket_addFirst433
#print axioms traceZeroQuotientBracket_lift433
#print axioms traceZeroPencilActualWitness433
#print axioms traceZeroSameRowPencil_entry433
#print axioms traceZeroSameColumnPencil_entry433

end LiftingAudit
