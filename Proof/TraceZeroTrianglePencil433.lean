module

public import TraceZeroDiagonalPencil433

@[expose] public section


/-! Native three-index roots detect the diagonal difference cocycle.
The root supported by an all-ones three-by-three block supplies the
additional cyclic comparison in characteristic three. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroOuterProduct_root433 (u v : I → k) (hu : u ≠ 0) (hv : v ≠ 0) (hd : v ⬝ᵥ u = 0) :
    vecMulVec u v ∈ traceZeroMatrixRoots I k := by
  have hu' : ∃ i, u i ≠ 0 := by
    by_contra h
    apply hu
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  have hv' : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hu'
  obtain ⟨j, hj⟩ := hv'
  let A := vecMulVec u v
  let C := A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hC : C.det ≠ 0 := by
    simpa only [C, A, Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.vecMulVec_apply] using mul_ne_zero hi hj
  have hr : C.rank = 1 := by simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hC
  have hRank : A.rank = 1 := by
    apply le_antisymm (Matrix.rank_vecMulVec_le u v)
    rw [← hr]
    exact Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  refine ⟨?_, hRank, ?_⟩
  · rw [Matrix.trace_vecMulVec, dotProduct_comm, hd]
  · rw [Matrix.vecMulVec_mul_vecMulVec, hd, zero_smul, Matrix.vecMulVec_zero]

omit [DecidableEq I] in
theorem traceZeroBracketOuterProduct_entry433 (u v : I → k) (A : Mat) (r s : I) :
    (B[vecMulVec u v, A]) r s = u r * (v ᵥ* A) s - (A *ᵥ u) r * v s := by
  rw [Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.vecMulVec_apply]

def traceZeroTriangleRoot433 (i j r : I) : Mat :=
  Matrix.vecMulVec (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1 + Pi.single r 1)

omit [Fintype I] in
theorem traceZeroTriangleRoot_matrix433 (i j r : I) :
    traceZeroTriangleRoot433 (k := k) i j r =
      E[i, i] - E[j, j] - E[i, j] + E[j, i] + E[i, r] + E[j, r] := by
  have he (a b : I) : vecMulVec (Pi.single a 1) (Pi.single b 1) = E[a, b] := by
    ext x y
    by_cases hx : a = x <;> by_cases hy : b = y <;>
      simp [Matrix.vecMulVec_apply, Matrix.single, hx, hy, eq_comm]
  simp only [traceZeroTriangleRoot433, Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_sub, he]
  abel

theorem traceZeroTriangleRoot_is_root433 (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    traceZeroTriangleRoot433 (k := k) i j r ∈ traceZeroMatrixRoots I k := by
  apply traceZeroOuterProduct_root433
  · intro h
    have hi := congrFun h i
    simp [hij] at hi
  · intro h
    have hr := congrFun h r
    simp [Ne.symm hir, Ne.symm hjr] at hr
  · have ht : (traceZeroTriangleRoot433 (k := k) i j r).trace = 0 := by
      rw [traceZeroTriangleRoot_matrix433]
      simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_single_eq_same,
        Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.trace_single_eq_of_ne _ _ _ hij.symm,
        Matrix.trace_single_eq_of_ne _ _ _ hir, Matrix.trace_single_eq_of_ne _ _ _ hjr, sub_self, add_zero]
    rw [traceZeroTriangleRoot433, Matrix.trace_vecMulVec, dotProduct_comm] at ht
    exact ht

theorem traceZeroAllOnesRoot_is_root433 (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (h₃ : (3 : k) = 0) :
    let w : I → k := Pi.single i 1 + Pi.single j 1 + Pi.single r 1
    vecMulVec w w ∈ traceZeroMatrixRoots I k := by
  let w : I → k := Pi.single i 1 + Pi.single j 1 + Pi.single r 1
  have hi : w i = 1 := by simp [w, hij, hir]
  have hj : w j = 1 := by simp [w, hij.symm, hjr]
  have hr : w r = 1 := by simp [w, hir.symm, hjr.symm]
  have hw : w ≠ 0 := by
    intro h
    rw [h, Pi.zero_apply] at hi
    exact zero_ne_one hi
  apply traceZeroOuterProduct_root433 w w hw hw
  change w ⬝ᵥ (Pi.single i 1 + Pi.single j 1 + Pi.single r 1) = 0
  rw [dotProduct_add, dotProduct_add, dotProduct_single_one, dotProduct_single_one,
    dotProduct_single_one, hi, hj, hr]
  linear_combination h₃

theorem traceZeroTrianglePencil_entry433 (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (Z A : Mat) (c : k) (h : Z = B[traceZeroTriangleRoot433 i j r, A] + c • (1 : Mat))
    (hri : Z r i = 0) (hrr : Z r r = 0) :
    Z j r - Z i r = Z j i - Z i i := by
  let u : I → k := Pi.single i 1 + Pi.single j 1
  let v : I → k := Pi.single i 1 - Pi.single j 1 + Pi.single r 1
  let f := v ᵥ* A
  let g := A *ᵥ u
  have hui : u i = 1 := by simp [u, hij]
  have huj : u j = 1 := by simp [u, hij.symm]
  have hur : u r = 0 := by simp [u, hir.symm, hjr.symm]
  have hvi : v i = 1 := by simp [v, hij, hir]
  have hvr : v r = 1 := by simp [v, hir.symm, hjr.symm]
  have hZ (a d : I) : Z a d = u a * f d - g a * v d + c * (1 : Mat) a d := by
    rw [h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [traceZeroTriangleRoot433, traceZeroBracketOuterProduct_entry433]
  have hg : g r = 0 := by
    rw [hZ, hur, hvi, Matrix.one_apply_ne hir.symm, zero_mul, zero_sub, mul_one, mul_zero, add_zero] at hri
    exact neg_eq_zero.mp hri
  have hc : c = 0 := by
    simp only [hZ, hur, hg, Matrix.one_apply_eq, zero_mul, sub_self, zero_add, mul_one] at hrr
    exact hrr
  rw [hZ j r, hZ i r, hZ j i, hZ i i, huj, hui, hvi, hvr, hc]
  ring

theorem traceZeroAllOnesCycle433 (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (Z A : Mat) (c : k)
    (h : let w : I → k := Pi.single i 1 + Pi.single j 1 + Pi.single r 1
      Z = B[Matrix.vecMulVec w w, A] + c • (1 : Mat)) :
    Z i j + Z j r + Z r i = Z j i + Z r j + Z i r := by
  let w : I → k := Pi.single i 1 + Pi.single j 1 + Pi.single r 1
  have hi : w i = 1 := by simp [w, hij, hir]
  have hj : w j = 1 := by simp [w, hij.symm, hjr]
  have hr : w r = 1 := by simp [w, hir.symm, hjr.symm]
  have hZ (a b : I) (hab : a ≠ b) : Z a b = w a * (w ᵥ* A) b - (A *ᵥ w) a * w b := by
    change Z = B[Matrix.vecMulVec w w, A] + c • (1 : Mat) at h
    rw [h, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero, add_zero,
      traceZeroBracketOuterProduct_entry433]
  rw [hZ i j hij, hZ j r hjr, hZ r i hir.symm,
    hZ j i hij.symm, hZ r j hjr.symm, hZ i r hir, hi, hj, hr]
  ring

#print axioms traceZeroOuterProduct_root433
#print axioms traceZeroBracketOuterProduct_entry433
#print axioms traceZeroTriangleRoot_matrix433
#print axioms traceZeroTriangleRoot_is_root433
#print axioms traceZeroAllOnesRoot_is_root433
#print axioms traceZeroTrianglePencil_entry433
#print axioms traceZeroAllOnesCycle433

end LiftingAudit
