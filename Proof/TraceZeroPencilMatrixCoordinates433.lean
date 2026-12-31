module

public import TraceZeroEvenElementaryRootLine433
public import TraceZeroSparsePencilCoordinates433

@[expose] public section


/-! Same-row and same-column root pencils, and the actual matrix
coordinates of their commutator images. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroWeightedSameRowRoot433 {i j r : I} (hij : i ≠ j)
    (hir : i ≠ r) (hjr : j ≠ r) (t : k) :
    E[i, j] + t • E[i, r] ∈ traceZeroMatrixRoots I k := by
  have hP : E[j, r] * E[j, r] = 0 := Matrix.single_mul_single_of_ne 1 j r j hjr.symm 1
  have hPN : E[j, r] * E[i, j] = 0 := Matrix.single_mul_single_of_ne 1 j r i hir.symm 1
  have hNP : E[i, j] * E[j, r] = E[i, r] := by
    rw [Matrix.single_mul_single_same, one_mul]
  have h := traceZeroTransvectionPreservesRoot433 E[j, r] E[i, j] hP
    (traceZeroElementaryMatrix_is_root433 i j hij) (-t)
  simp only [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h
  rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPN, smul_zero, sub_zero,
    Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hNP] at h

theorem traceZeroWeightedSameColumnRoot433 {i j r : I} (hij : i ≠ j)
    (hir : i ≠ r) (hrj : r ≠ j) (t : k) :
    E[i, j] + t • E[r, j] ∈ traceZeroMatrixRoots I k := by
  have hP : E[r, i] * E[r, i] = 0 := Matrix.single_mul_single_of_ne 1 r i r hir 1
  have hPN : E[r, i] * E[i, j] = E[r, j] := by
    rw [Matrix.single_mul_single_same, one_mul]
  have hNP : E[i, j] * E[r, i] = 0 := Matrix.single_mul_single_of_ne 1 i j r hrj.symm 1
  have hRP : E[r, j] * E[r, i] = 0 := Matrix.single_mul_single_of_ne 1 r j r hrj.symm 1
  have h := traceZeroTransvectionPreservesRoot433 E[r, i] E[i, j] hP
    (traceZeroElementaryMatrix_is_root433 i j hij) t
  rwa [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hPN, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.add_mul, hNP, Matrix.smul_mul, hRP, smul_zero, add_zero, smul_zero, sub_zero] at h

theorem traceZeroSameRowRoot433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    E[i, j] + E[i, r] ∈ traceZeroMatrixRoots I k := by
  simpa only [one_smul] using traceZeroWeightedSameRowRoot433 hij hir hjr (1 : k)

theorem traceZeroSameColumnRoot433 {i j r : I} (hij : i ≠ j) (hir : i ≠ r) (hrj : r ≠ j) :
    E[i, j] + E[r, j] ∈ traceZeroMatrixRoots I k := by
  simpa only [one_smul] using traceZeroWeightedSameColumnRoot433 hij hir hrj (1 : k)

#print axioms traceZeroWeightedSameRowRoot433
#print axioms traceZeroWeightedSameColumnRoot433
#print axioms traceZeroSameRowRoot433
#print axioms traceZeroSameColumnRoot433

end LiftingAudit
