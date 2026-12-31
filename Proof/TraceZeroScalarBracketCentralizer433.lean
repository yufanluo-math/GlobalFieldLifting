module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section


/-! In the perfect ranks of the manuscript, the literal matrix quotient
by scalars has zero centralizer for the adjoint trace-zero action. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 620000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k

abbrev traceZeroScalarLine (k I : Type*) [Field k] [Fintype I] [DecidableEq I] :
    Submodule k (Matrix I I k) :=
  Submodule.span k ({(1 : Matrix I I k)} : Set _)

theorem matrix_exists_third_index433 (hn : 3 ≤ Fintype.card I) {i j : I} (hij : i ≠ j) :
    ∃ l : I, l ≠ i ∧ l ≠ j := by
  by_contra hd
  have hs : (Finset.univ : Finset I) ⊆ {i, j} := by
    intro l _
    by_contra hl
    have hli : l ≠ i := by
      intro h
      subst l
      exact hl (Finset.mem_insert_self _ _)
    have hlj : l ≠ j := fun h => hl (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    exact hd ⟨l, hli, hlj⟩
  have hc : Fintype.card I ≤ 2 := by
    simpa only [Finset.card_univ, Finset.card_pair hij] using Finset.card_le_card hs
  omega

theorem offDiagonalScalarBracket_zero433
    (hrank : 3 ≤ Fintype.card I ∨ (Fintype.card I : k) ≠ 0)
    (A : Mat) {i j : I} (hij : i ≠ j) (c : k)
    (h : single i j 1 * A - A * single i j 1 = c • (1 : Mat)) : c = 0 := by
  rcases hrank with hn | hn
  · obtain ⟨l, hli, hlj⟩ := matrix_exists_third_index433 hn hij
    have hl := congrArg (fun B : Mat => B l l) h
    simpa only [Matrix.sub_apply, single_mul_apply_of_ne 1 i j l l hli A,
      mul_single_apply_of_ne 1 i j l l hlj A, sub_zero, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] using hl.symm
  · have ht := congrArg Matrix.trace h
    have hz : c * (Fintype.card I : k) = 0 := by
      simpa only [Matrix.trace_sub, Matrix.trace_mul_comm (single i j 1 : Mat) A,
        sub_self, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using ht.symm
    exact (mul_eq_zero.mp hz).resolve_right hn

theorem scalar_of_offDiagonalBrackets_zero433 [Nonempty I] (A : Mat)
    (h : ∀ i j : I, i ≠ j → single i j 1 * A - A * single i j 1 = 0) :
    ∃ c : k, A = c • (1 : Mat) := by
  let a : I := Classical.choice ‹Nonempty I›
  refine ⟨A a a, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a
    · subst i
      simp
    · have hd := congrArg (fun B : Mat => B a i) (h a i (Ne.symm hi))
      have hdiag : A i i - A a a = 0 := by
        simpa only [Matrix.sub_apply, Matrix.zero_apply, single_mul_apply_same,
          mul_single_apply_same, one_mul, mul_one] using hd
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        sub_eq_zero.mp hdiag
  · have ho := congrArg (fun B : Mat => B j j) (h j i (Ne.symm hij))
    have hzero : A i j = 0 := by
      simpa only [Matrix.sub_apply, Matrix.zero_apply, single_mul_apply_same,
        mul_single_apply_of_ne 1 j i j j (Ne.symm hij) A, one_mul, sub_zero] using ho
    simpa only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using hzero

/-- The adjoint action of a fixed matrix passes to the actual scalar quotient. -/
def traceZeroScalarQuotientBracket (X : Mat) :
    (Mat ⧸ traceZeroScalarLine k I) →ₗ[k] (Mat ⧸ traceZeroScalarLine k I) := by
  let f : Mat →ₗ[k] Mat :=
    { toFun := fun A => X * A - A * X
      map_add' := fun A B => by simp only [mul_add, add_mul, add_sub_add_comm]
      map_smul' := fun c A => by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub,
        RingHom.id_apply] }
  refine (traceZeroScalarLine k I).mapQ (traceZeroScalarLine k I) f ?_
  apply Submodule.span_le.mpr
  intro A hA
  rw [Set.mem_singleton_iff] at hA
  subst A
  change X * 1 - 1 * X ∈ traceZeroScalarLine k I
  rw [mul_one, one_mul, sub_self]
  exact (traceZeroScalarLine k I).zero_mem

theorem traceZeroScalarQuotient_fixed_eq_zero433 [Nonempty I]
    (hrank : 3 ≤ Fintype.card I ∨ (Fintype.card I : k) ≠ 0)
    (qA : Mat ⧸ traceZeroScalarLine k I)
    (h : ∀ X : Mat, X.trace = 0 → traceZeroScalarQuotientBracket X qA = 0) : qA = 0 := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) qA
  have hzero (i j : I) (hij : i ≠ j) : single i j 1 * A - A * single i j 1 = 0 := by
    have hx := h (single i j 1) (trace_single_eq_of_ne i j 1 hij)
    change (Submodule.Quotient.mk (single i j 1 * A - A * single i j 1) :
      Mat ⧸ traceZeroScalarLine k I) = 0 at hx
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k I)).mp hx)
    rw [← hc, offDiagonalScalarBracket_zero433 hrank A hij c hc.symm, zero_smul]
  obtain ⟨c, hc⟩ := scalar_of_offDiagonalBrackets_zero433 A hzero
  exact (Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k I)).mpr
    (Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)

#print axioms offDiagonalScalarBracket_zero433
#print axioms scalar_of_offDiagonalBrackets_zero433
#print axioms traceZeroScalarQuotient_fixed_eq_zero433

end LiftingAudit
