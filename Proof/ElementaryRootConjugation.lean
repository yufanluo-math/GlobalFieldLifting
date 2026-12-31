module

public import ElementaryRootTestPath
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryRootConjugation

open Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "SL" => SpecialLinearGroup I R

/-- The product of any literal list of elementary transvections. -/
abbrev word (T : List (TransvectionStruct I R)) : SL :=
  (T.map TransvectionStruct.toSpecialLinearGroup).prod

theorem word_append (X Y : List (TransvectionStruct I R)) : word (X ++ Y) = word X * word Y := by
  simp only [word, List.map_append, List.prod_append]

theorem word_single {i j : I} (h : i ≠ j) (t : R) :
    word [⟨i, j, h, t⟩] = SpecialLinearGroup.transvection h t := by
  simp [word, TransvectionStruct.toSpecialLinearGroup_def]

theorem conjugate_mul (g h : SL) (X : Mat) :
    conjugateMatrix (g * h) X = conjugateMatrix g (conjugateMatrix h X) := by
  simp only [conjugateMatrix, mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

theorem conjugate_one (X : Mat) : conjugateMatrix (1 : SL) X = X := by
  simp [conjugateMatrix]

theorem conjugate_sub (g : SL) (X Y : Mat) :
    conjugateMatrix g (X - Y) = conjugateMatrix g X - conjugateMatrix g Y := by
  simp [conjugateMatrix, mul_sub, sub_mul]

theorem conjugate_smul (g : SL) (t : R) (X : Mat) :
    conjugateMatrix g (t • X) = t • conjugateMatrix g X := by
  simp [conjugateMatrix]

/-- In particular an elementary conjugate of a trace-zero matrix has
trace zero over the original ring. -/
theorem trace_conjugate (g : SL) (X : Mat) : (conjugateMatrix g X).trace = X.trace := by
  rw [conjugateMatrix, Matrix.trace_mul_comm]
  have hg : (g⁻¹ : SL).1 * g.1 = (1 : Mat) := congrArg Subtype.val (inv_mul_cancel g)
  rw [← Matrix.mul_assoc, hg, one_mul]

/-- The exact quadratic expansion of elementary conjugation, valid
integrally. -/
theorem conjugate_transvection {i j : I} (h : i ≠ j) (t : R) (X : Mat) :
    conjugateMatrix (SpecialLinearGroup.transvection h t) X =
      X + single i j t * X - X * single i j t - single i j t * X * single i j t := by
  rw [conjugateMatrix, SpecialLinearGroup.transvection_inv]
  simp only [SpecialLinearGroup.transvection_coe, ← Matrix.single_neg, mul_add, add_mul,
    one_mul, mul_one, mul_neg, sub_eq_add_neg]
  abel

/-- The reverse transvection of coefficient one supplies the missing
diagonal difference from the two opposite roots. -/
theorem conjugate_reverse_root {i j : I} (h : i ≠ j) :
    conjugateMatrix (SpecialLinearGroup.transvection h.symm (1 : R)) (single i j 1) =
      single i j 1 + (single j j 1 - single i i 1) - single j i 1 := by
  rw [conjugate_transvection]
  simp only [Matrix.single_mul_single_same, mul_one]
  abel

/-- The manuscript’s rank-two choice separates the corresponding
off-diagonal entry after one elementary conjugation. -/
theorem conjugate_diagonal_single {i j : I} (h : i ≠ j) :
    conjugateMatrix (SpecialLinearGroup.transvection h (1 : R)) (single i i 1) =
      single i i 1 - single i j 1 := by
  rw [conjugate_transvection]
  simp [single_mul_single_of_ne _ _ _ _ h.symm]

/-- For the higher-rank diagonal difference the same change is twice
the root; no inverse of two is used in the integral frame. -/
theorem conjugate_diagonal_difference {i j : I} (h : i ≠ j) :
    conjugateMatrix (SpecialLinearGroup.transvection h (1 : R)) (single i i 1 - single j j 1) =
      single i i 1 - single j j 1 - (single i j 1 + single i j 1) := by
  rw [conjugate_transvection]
  simp only [mul_sub, sub_mul, single_mul_single_of_ne _ _ _ _ h.symm,
    single_mul_single_same, mul_one, zero_sub, sub_zero, neg_mul, neg_zero]
  abel

#print axioms trace_conjugate
#print axioms conjugate_reverse_root
#print axioms conjugate_diagonal_single
#print axioms conjugate_diagonal_difference

end LiftingAudit.ElementaryRootConjugation
