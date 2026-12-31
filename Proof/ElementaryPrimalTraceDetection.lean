module

public import SignedSwapRootTransport

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryPrimalTraceDetection

open Matrix ElementaryRootConjugation SignedSwapRootTransport

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "Word" => List (TransvectionStruct I R)

/-- With the manuscript's rank-two choice of diagonal test matrix,
its elementary orbit separates every nonzero integral matrix. -/
theorem exists_elementary_primal_single {a b : I} (hab : a ≠ b) (X : Mat) (hX : X ≠ 0) :
    ∃ U : Word, (conjugateMatrix (word U) (single a a 1) * X).trace ≠ 0 := by
  by_contra! hv
  apply hX
  have eval (i j : I) (hij : i ≠ j) : X i i = 0 ∧ X j i = 0 := by
    obtain ⟨U, _, _, _, hu, _⟩ := exists_word_transport (R := R) hab hij
    have hi := hv U
    rw [hu] at hi
    have hijX := hv ([⟨i, j, hij, 1⟩] ++ U)
    rw [word_append, conjugate_mul, hu, word_single, conjugate_diagonal_single hij,
      sub_mul, Matrix.trace_sub, hi, zero_sub, neg_eq_zero] at hijX
    rw [Matrix.trace_single_mul, one_smul] at hi hijX
    exact ⟨hi, hijX⟩
  ext i j
  change X i j = 0
  by_cases hij : i = j
  · subst j
    by_cases hi : i = a
    · subst i
      exact (eval a b hab).1
    · exact (eval i a hi).1
  · exact (eval j i (Ne.symm hij)).2

/-- The characteristic-zero diagonal-difference test separates every
nonzero trace-zero matrix. The conjugating word stays integral even
when two or the rank is not a unit. -/
theorem exists_elementary_primal_difference [IsDomain R] [CharZero R] {a b : I} (hab : a ≠ b)
    (X : Mat) (htrace : X.trace = 0) (hX : X ≠ 0) :
    ∃ U : Word, (conjugateMatrix (word U) (single a a 1 - single b b 1) * X).trace ≠ 0 := by
  by_contra! hv
  apply hX
  have eval (i j : I) (hij : i ≠ j) : X i i = X j j ∧ X j i = 0 := by
    obtain ⟨U, _, _, _, hi, hj⟩ := exists_word_transport (R := R) hab hij
    have he : conjugateMatrix (word U) (single a a 1 - single b b 1) =
        (single i i 1 - single j j 1 : Mat) := by
      rw [conjugate_sub, hi, hj]
    have hd := hv U
    rw [he] at hd
    have hE := hv ([⟨i, j, hij, 1⟩] ++ U)
    rw [word_append, conjugate_mul, he, word_single, conjugate_diagonal_difference hij,
      sub_mul, Matrix.trace_sub, hd, zero_sub, neg_eq_zero, add_mul, Matrix.trace_add] at hE
    rw [sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul,
      one_smul, one_smul, sub_eq_zero] at hd
    have h₂ : (2 : R) * X j i = 0 := by
      simpa only [Matrix.trace_single_mul, one_smul, two_mul] using hE
    exact ⟨hd, (mul_eq_zero.mp h₂).resolve_left two_ne_zero⟩
  have hdiag (i : I) : X i i = X a a := by
    obtain rfl | h := eq_or_ne i a
    · rfl
    · exact (eval i a h).1
  let : Nonempty I := ⟨a⟩
  have hn : (Fintype.card I : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : (Fintype.card I : R) * X a a = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] using htrace
  have hzero := (mul_eq_zero.mp hsum).resolve_left hn
  ext i j
  change X i j = 0
  obtain rfl | h := eq_or_ne i j
  · exact (hdiag i).trans hzero
  · exact (eval j i (Ne.symm h)).2

omit [DecidableEq I] in
/-- Literal trace evaluation uses the transpose as its weight matrix
in the existing simultaneous elementary path theorem. -/
theorem weighted_transpose_eq_trace (X A : Mat) :
    weightedMatrixEntries Xᵀ A = (A * X).trace := by
  simp [weightedMatrixEntries, Matrix.trace, Matrix.mul_apply, mul_comm]

#print axioms exists_elementary_primal_single
#print axioms exists_elementary_primal_difference
#print axioms weighted_transpose_eq_trace

end LiftingAudit.ElementaryPrimalTraceDetection
