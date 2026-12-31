module

public import TraceZeroPencilMatrixCoordinates433

@[expose] public section


/-! The diagonal matrix difference sits in the usual native root
pencil. The trace and off-block entries of its bracket are computed
on the original matrices, in arbitrary rank. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

def traceZeroDiagonalDifference433 (i j : I) : sl :=
  ⟨E[i, i] - E[j, j], by
    change (E[i, i] - E[j, j]).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, sub_self]⟩

def traceZeroDiagonalPencil433 (i j : I) (hij : i ≠ j) (t : k) : sl :=
  traceZeroElementaryMatrix433 i j hij + t • traceZeroDiagonalDifference433 i j -
    t ^ 2 • traceZeroElementaryMatrix433 j i hij.symm

omit [Fintype I] in
private theorem nativeSingle_vecMulVec433 (i j : I) :
    E[i, j] = Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.vecMulVec_apply, Matrix.single, ha, hb, eq_comm]

theorem traceZeroDiagonalPencil_factored433 (i j : I) (hij : i ≠ j) (t : k) :
    (traceZeroDiagonalPencil433 i j hij t : Mat) =
      Matrix.vecMulVec ((Pi.single i 1 : I → k) - t • Pi.single j 1)
        (t • Pi.single i 1 + Pi.single j 1) := by
  change E[i, j] + t • (E[i, i] - E[j, j]) - t ^ 2 • E[j, i] = _
  rw [Matrix.sub_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add,
    Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec,
    ← nativeSingle_vecMulVec433, ← nativeSingle_vecMulVec433, ← nativeSingle_vecMulVec433,
    ← nativeSingle_vecMulVec433, smul_sub, smul_smul, ← pow_two]
  abel

theorem traceZeroDiagonalPencil_is_root433 (i j : I) (hij : i ≠ j) (t : k) :
    (traceZeroDiagonalPencil433 i j hij t : Mat) ∈ traceZeroMatrixRoots I k := by
  have hP : E[j, i] * E[j, i] = 0 := Matrix.single_mul_single_of_ne 1 j i j hij 1
  have hPX : E[j, i] * E[i, j] = E[j, j] := by rw [Matrix.single_mul_single_same, one_mul]
  have hXP : E[i, j] * E[j, i] = E[i, i] := by rw [Matrix.single_mul_single_same, one_mul]
  have hYP : E[j, j] * E[j, i] = E[j, i] := by rw [Matrix.single_mul_single_same, one_mul]
  have hr := traceZeroTransvectionPreservesRoot433 E[j, i] E[i, j] hP
    (traceZeroElementaryMatrix_is_root433 i j hij) (-t)
  have hmat : ((1 : Mat) + (-t) • E[j, i]) * E[i, j] * (1 - (-t) • E[j, i]) =
      (traceZeroDiagonalPencil433 i j hij t : Mat) := by
    change ((1 : Mat) + (-t) • E[j, i]) * E[i, j] * (1 - (-t) • E[j, i]) =
      E[i, j] + t • (E[i, i] - E[j, j]) - t ^ 2 • E[j, i]
    simp only [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPX, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, hXP, hYP, smul_sub, smul_sub,
      smul_smul, ← pow_two]
    abel
  exact hmat ▸ hr

theorem traceZeroDiagonalPencil_tracePair433 (i j : I) (hij : i ≠ j) (t : k) (A : Mat) :
    ((traceZeroDiagonalPencil433 i j hij t : Mat) * A).trace =
      t * (A i i - A j j) + A j i - t ^ 2 * A i j := by
  change ((E[i, j] + t • (E[i, i] - E[j, j]) - t ^ 2 • E[j, i]) * A).trace = _
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_single_mul, one_mul, smul_eq_mul]
  ring

theorem traceZeroDiagonalPencil_bracketOffBlock433 (i j : I) (hij : i ≠ j) (t : k) (A : Mat) :
    let Z := B[(traceZeroDiagonalPencil433 i j hij t : Mat), A]
    (∀ r : I, r ≠ i → r ≠ j → Z r i = t * Z r j) ∧
      (∀ s : I, s ≠ i → s ≠ j → Z j s = -t * Z i s) ∧
      ∀ r s : I, r ≠ i → r ≠ j → s ≠ i → s ≠ j → Z r s = 0 := by
  let u : I → k := Pi.single i 1 - t • Pi.single j 1
  let v : I → k := t • Pi.single i 1 + Pi.single j 1
  let Z := B[(traceZeroDiagonalPencil433 i j hij t : Mat), A]
  have hf : (traceZeroDiagonalPencil433 i j hij t : Mat) = Matrix.vecMulVec u v :=
    traceZeroDiagonalPencil_factored433 i j hij t
  have hZ (a b : I) : Z a b = u a * (v ᵥ* A) b - (A *ᵥ u) a * v b := by
    change (B[(traceZeroDiagonalPencil433 i j hij t : Mat), A]) a b = _
    rw [hf, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
  have hui : u i = 1 := by simp [u, Pi.single_eq_of_ne hij]
  have huj : u j = -t := by simp [u, Pi.single_eq_of_ne hij.symm]
  have hvi : v i = t := by simp [v, Pi.single_eq_of_ne hij]
  have hvj : v j = 1 := by simp [v, Pi.single_eq_of_ne hij.symm]
  have hu0 (r : I) (hri : r ≠ i) (hrj : r ≠ j) : u r = 0 := by
    simp [u, Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
  have hv0 (r : I) (hri : r ≠ i) (hrj : r ≠ j) : v r = 0 := by
    simp [v, Pi.single_eq_of_ne hri, Pi.single_eq_of_ne hrj]
  refine ⟨?_, ?_, ?_⟩
  · intro r hri hrj
    change Z r i = t * Z r j
    rw [hZ r i, hZ r j, hu0 r hri hrj, hvi, hvj]
    ring
  · intro s hsi hsj
    change Z j s = -t * Z i s
    rw [hZ j s, hZ i s, huj, hui, hv0 s hsi hsj]
    ring
  · intro r s hri hrj hsi hsj
    change Z r s = 0
    rw [hZ r s, hu0 r hri hrj, hv0 s hsi hsj, zero_mul, mul_zero, sub_self]

#print axioms traceZeroDiagonalDifference433
#print axioms traceZeroDiagonalPencil_factored433
#print axioms traceZeroDiagonalPencil_is_root433
#print axioms traceZeroDiagonalPencil_tracePair433
#print axioms traceZeroDiagonalPencil_bracketOffBlock433

end LiftingAudit
