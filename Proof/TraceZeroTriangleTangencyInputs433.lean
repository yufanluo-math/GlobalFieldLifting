module

public import TraceZeroTrianglePencil433
public import TraceZeroPencilCoefficientCoherence433
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Read the triangular and exceptional three-cycle scalar equations
from tangency of the actual diagonal-normalized linear map. -/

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
local notation "H[" i "," j "]" => traceZeroDiagonalDifference433 i j
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroTriangleEquation_ofTangency433 (T : sl →ₗ[k] Q) (b μ : I → I → k)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (hOff : ∀ i j (_hij : i ≠ j),
      T (traceZeroElementaryMatrix433 i j _hij) = q (b i j • E[i, j]))
    (hDiag : ∀ i j, i ≠ j → T H[i, j] = q (μ i j • (E[i, i] - E[j, j])))
    (hPair : ∀ i j, i ≠ j → b i j + b j i = 2 * μ i j)
    (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    b i j + b j r - b i r = μ i j := by
  let X : sl := H[i, j] - traceZeroElementaryMatrix433 i j hij +
    traceZeroElementaryMatrix433 j i hij.symm + traceZeroElementaryMatrix433 i r hir +
    traceZeroElementaryMatrix433 j r hjr
  let Z : Mat := μ i j • (E[i, i] - E[j, j]) - b i j • E[i, j] +
    b j i • E[j, i] + b i r • E[i, r] + b j r • E[j, r]
  have hX : (X : Mat) = traceZeroTriangleRoot433 i j r :=
    (traceZeroTriangleRoot_matrix433 i j r).symm
  have hZ : T X = q Z := by
    simp only [X, Z, map_sub, map_add, map_smul, hDiag i j hij, hOff]
  have ht := hT X (hX.symm ▸ traceZeroTriangleRoot_is_root433 i j r hij hir hjr)
  rw [hX, hZ] at ht
  obtain ⟨W, c, hW⟩ := traceZeroQuotientBracket_lift433 _ _ ht
  have hri : Z r i = 0 := by
    simp [Z, Matrix.single, hir, hjr]
  have hrr : Z r r = 0 := by
    simp [Z, Matrix.single, hir, hjr]
  have he := traceZeroTrianglePencil_entry433 i j r hij hir hjr Z W c hW hri hrr
  have hs : b j r - b i r = b j i - μ i j := by
    simpa [Z, Matrix.single, hij, hir, hjr, hij.symm, hir.symm, hjr.symm, Matrix.smul_apply]
      using he
  linear_combination hs + hPair i j hij

theorem traceZeroTriangleCycle_ofTangency433 (T : sl →ₗ[k] Q) (b μ : I → I → k)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (hOff : ∀ i j (_hij : i ≠ j),
      T (traceZeroElementaryMatrix433 i j _hij) = q (b i j • E[i, j]))
    (hDiag : ∀ i j, i ≠ j → T H[i, j] = q (μ i j • (E[i, i] - E[j, j])))
    (h₃ : (3 : k) = 0)
    (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    b i j + b j r + b r i = b j i + b r j + b i r := by
  let w : I → k := Pi.single i 1 + Pi.single j 1 + Pi.single r 1
  let N : Mat := Matrix.vecMulVec w w
  let X : sl := H[i, r] + H[j, r] + traceZeroElementaryMatrix433 i j hij +
    traceZeroElementaryMatrix433 j r hjr + traceZeroElementaryMatrix433 r i hir.symm +
    traceZeroElementaryMatrix433 j i hij.symm + traceZeroElementaryMatrix433 r j hjr.symm +
    traceZeroElementaryMatrix433 i r hir
  let Z : Mat := μ i r • (E[i, i] - E[r, r]) + μ j r • (E[j, j] - E[r, r]) +
    b i j • E[i, j] + b j r • E[j, r] + b r i • E[r, i] +
    b j i • E[j, i] + b r j • E[r, j] + b i r • E[i, r]
  have hOuter (a d : I) : Matrix.vecMulVec (Pi.single a 1) (Pi.single d 1) = E[a, d] := by
    exact (Matrix.single_eq_single_vecMulVec_single a d).symm
  have hTriple : E[r, r] + E[r, r] + E[r, r] = 0 := by
    have h : (3 : k) • E[r, r] = 0 := by rw [h₃, zero_smul]
    rw [show (3 : k) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul] at h
    exact h
  have hX : (X : Mat) = N := by
    change E[i, i] - E[r, r] + (E[j, j] - E[r, r]) + E[i, j] + E[j, r] + E[r, i] +
      E[j, i] + E[r, j] + E[i, r] = N
    have hcalc : E[i, i] - E[r, r] + (E[j, j] - E[r, r]) + E[i, j] + E[j, r] + E[r, i] +
        E[j, i] + E[r, j] + E[i, r] = N - (E[r, r] + E[r, r] + E[r, r]) := by
      simp only [N, w, Matrix.add_vecMulVec, Matrix.vecMulVec_add, hOuter]
      abel
    rw [hcalc, hTriple, sub_zero]
  have hZ : T X = q Z := by
    simp only [X, Z, map_add, map_smul, hDiag i r hir, hDiag j r hjr, hOff]
  have hN : N ∈ traceZeroMatrixRoots I k := traceZeroAllOnesRoot_is_root433 i j r hij hir hjr h₃
  have ht := hT X (hX.symm ▸ hN)
  rw [hX, hZ] at ht
  obtain ⟨W, c, hW⟩ := traceZeroQuotientBracket_lift433 N Z ht
  have he := traceZeroAllOnesCycle433 i j r hij hir hjr Z W c hW
  simpa [Z, Matrix.single, hij, hir, hjr, hij.symm, hir.symm, hjr.symm, Matrix.smul_apply]
    using he

#print axioms traceZeroTriangleEquation_ofTangency433
#print axioms traceZeroTriangleCycle_ofTangency433

end LiftingAudit
