module

public import ElementaryRootConjugation
public import Mathlib.Tactic.Abel

@[expose] public section


noncomputable section

namespace LiftingAudit.SignedSwapRootTransport

open Matrix ElementaryRootConjugation

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "SL" => SpecialLinearGroup I R
local notation "T" => SpecialLinearGroup.transvection

/-- A signed transposition is a word of three elementary matrices.
For equal indices, use the empty word. -/
def swapWord (i j : I) : List (TransvectionStruct I R) :=
  if h : i = j then [] else [⟨i, j, h, 1⟩, ⟨j, i, Ne.symm h, -1⟩, ⟨i, j, h, 1⟩]

private theorem word_swapWord_ne {i j : I} (h : i ≠ j) :
    word (swapWord i j : List (TransvectionStruct I R)) = T h 1 * T h.symm (-1) * T h 1 := by
  simp [swapWord, h, word, TransvectionStruct.toSpecialLinearGroup_def, mul_assoc]

omit [Fintype I] in
/-- The sign with which the signed swap transports a basis vector. -/
def swapSign (i j x : I) : R := if i ≠ j ∧ x = i then -1 else 1

omit [Fintype I] in
theorem isUnit_swapSign (i j x : I) : IsUnit (swapSign (R := R) i j x) := by
  unfold swapSign
  split <;> simp

omit [Fintype I] in
theorem swapSign_mul_self (i j x : I) : swapSign (R := R) i j x * swapSign i j x = 1 := by
  unfold swapSign
  split <;> simp

private theorem transvection_fixed_other {i j x : I} (h : i ≠ j) (hx : x ≠ j) (t : R) :
    T h t • (Pi.single x 1 : I → R) = Pi.single x 1 := by
  change (T h t).1 *ᵥ (Pi.single x 1 : I → R) = Pi.single x 1
  rw [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    Pi.single_eq_of_ne hx.symm, mul_zero, zero_smul, add_zero]

theorem swapWord_smul_basis (i j x : I) :
    word (swapWord i j : List (TransvectionStruct I R)) • (Pi.single x 1 : I → R) =
      swapSign (R := R) i j x • Pi.single (Equiv.swap i j x) 1 := by
  by_cases h : i = j
  · subst j
    simp [swapWord, word, swapSign]
  rw [word_swapWord_ne h]
  by_cases hx : x = i
  · subst x
    rw [Equiv.swap_apply_left, swapSign, if_pos ⟨h, rfl⟩, neg_one_smul, mul_smul, mul_smul,
      SpecialLinearGroup.transvection_smul_single_fst h,
      SpecialLinearGroup.transvection_smul_single_snd (Ne.symm h), neg_one_smul, smul_add, smul_neg,
      SpecialLinearGroup.transvection_smul_single_fst h,
      SpecialLinearGroup.transvection_smul_single_snd h, one_smul]
    abel
  by_cases hy : x = j
  · subst x
    rw [Equiv.swap_apply_right]
    have hmid : T (Ne.symm h) (-1 : R) • (T h (1 : R) • (Pi.single j 1 : I → R)) = Pi.single i 1 := by
      rw [SpecialLinearGroup.transvection_smul_single_snd h, one_smul, smul_add,
        SpecialLinearGroup.transvection_smul_single_fst (Ne.symm h),
        SpecialLinearGroup.transvection_smul_single_snd (Ne.symm h), neg_one_smul]
      abel
    rw [mul_smul, mul_smul, hmid, SpecialLinearGroup.transvection_smul_single_fst h]
    simp [swapSign, hx]
  · rw [Equiv.swap_apply_of_ne_of_ne hx hy, mul_smul, mul_smul,
      transvection_fixed_other h hy, transvection_fixed_other (Ne.symm h) hx,
      transvection_fixed_other h hy]
    simp [swapSign, hx]

private theorem signedSwap_entries {i j : I} (h : i ≠ j) (t : R) (ht : t * t = 1) :
    ((T h t * T (Ne.symm h) (-t) * T h t).1 : Mat) =
      1 - single i i 1 - single j j 1 + single i j t - single j i t := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.transvection_coe, ← single_neg,
    add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ (Ne.symm h), ht, add_zero]
  abel

theorem swapWord_transpose (i j : I) :
    ((word (swapWord i j : List (TransvectionStruct I R))).1 : Mat)ᵀ =
      (word (swapWord i j : List (TransvectionStruct I R)))⁻¹.1 := by
  by_cases h : i = j
  · subst j
    simp [swapWord, word]
  rw [word_swapWord_ne h, signedSwap_entries h 1 (by simp)]
  simp only [mul_inv_rev, SpecialLinearGroup.transvection_inv, neg_neg]
  have hmat := signedSwap_entries h (-1 : R) (by simp)
  rw [neg_neg] at hmat
  rw [← mul_assoc, hmat]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single,
    ← single_neg, sub_neg_eq_add]
  abel

/-- The signed swap conjugates a matrix unit to the permuted matrix
unit, with the product of its two basis-vector signs. -/
theorem swapWord_conjugate_single (i j x y : I) (c : R) :
    conjugateMatrix (word (swapWord i j)) (single x y c) =
      single (Equiv.swap i j x) (Equiv.swap i j y) (swapSign i j x * swapSign i j y * c) := by
  let g : SL := word (swapWord i j)
  have root : conjugateMatrix g (single x y 1) =
      single (Equiv.swap i j x) (Equiv.swap i j y) (swapSign i j x * swapSign i j y : R) := by
    rw [conjugateMatrix, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, ← swapWord_transpose i j, Matrix.vecMul_transpose]
    change vecMulVec (g • (Pi.single x 1 : I → R)) (g • (Pi.single y 1 : I → R)) = _
    rw [swapWord_smul_basis, swapWord_smul_basis, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      ← Matrix.single_eq_single_vecMulVec_single, Matrix.smul_single, Matrix.smul_single]
    simp [smul_eq_mul]
  have hs : c • (single x y 1 : Mat) = single x y c := by simp [smul_eq_mul]
  change conjugateMatrix g (single x y c) = _
  rw [← hs, conjugate_smul, root, Matrix.smul_single, smul_eq_mul, mul_comm c]

theorem swapWord_conjugate_diagonal (i j x : I) (c : R) :
    conjugateMatrix (word (swapWord i j)) (single x x c) =
      single (Equiv.swap i j x) (Equiv.swap i j x) c := by
  rw [swapWord_conjugate_single, swapSign_mul_self, one_mul]

/-- Two signed swaps transport any ordered pair of distinct indices
to any other such pair. The off-diagonal coefficient is a unit and
the corresponding diagonal coefficients are unchanged. -/
theorem exists_word_transport {a b i j : I} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ (U : List (TransvectionStruct I R)) (c : R), IsUnit c ∧
      conjugateMatrix (word U) (single a b 1) = single i j c ∧
      conjugateMatrix (word U) (single a a 1) = single i i 1 ∧
      conjugateMatrix (word U) (single b b 1) = single j j 1 := by
  let b' := Equiv.swap a i b
  have hb'i : b' ≠ i := by
    intro h
    exact hab ((Equiv.swap a i).injective ((Equiv.swap_apply_left a i).trans h.symm))
  have hfixed : Equiv.swap b' j i = i := Equiv.swap_apply_of_ne_of_ne hb'i.symm hij
  refine ⟨swapWord b' j ++ swapWord a i, swapSign b' j i * swapSign b' j b' *
    (swapSign a i a * swapSign a i b), ?_, ?_, ?_, ?_⟩
  · exact ((isUnit_swapSign b' j i).mul (isUnit_swapSign b' j b')).mul
      ((isUnit_swapSign a i a).mul (isUnit_swapSign a i b))
  · rw [word_append, conjugate_mul, swapWord_conjugate_single, Equiv.swap_apply_left, mul_one]
    change conjugateMatrix (word (swapWord b' j)) (single i b' _) = _
    rw [swapWord_conjugate_single, hfixed, Equiv.swap_apply_left]
  · rw [word_append, conjugate_mul, swapWord_conjugate_diagonal, Equiv.swap_apply_left,
      swapWord_conjugate_diagonal, hfixed]
  · rw [word_append, conjugate_mul, swapWord_conjugate_diagonal]
    change conjugateMatrix (word (swapWord b' j)) (single b' b' 1) = _
    rw [swapWord_conjugate_diagonal, Equiv.swap_apply_left]

#print axioms swapWord_smul_basis
#print axioms swapWord_transpose
#print axioms swapWord_conjugate_single
#print axioms exists_word_transport

end LiftingAudit.SignedSwapRootTransport
