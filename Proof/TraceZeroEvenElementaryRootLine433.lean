module

public import TraceZeroEvenSemilinearConjugation433
public import TraceZeroEvenFrameCoordinates433

@[expose] public section


/-! The even-characteristic linear coefficient and matrix coordinates
show that a nonconstant Frobenius component preserves each elementary
root line in the actual scalar quotient. -/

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

def traceZeroElementaryMatrix433 (i j : I) (hij : i ≠ j) : sl :=
  ⟨E[i, j], Matrix.trace_single_eq_of_ne i j 1 hij⟩

theorem traceZeroElementaryMatrix_is_root433 (i j : I) (hij : i ≠ j) :
    E[i, j] ∈ traceZeroMatrixRoots I k := by
  have hFactor : E[i, j] = vecMulVec (Pi.single i 1) (Pi.single j 1) := by
    ext a b
    by_cases ha : i = a <;> by_cases hb : j = b <;>
      simp [Matrix.vecMulVec_apply, Matrix.single, ha, hb, eq_comm]
  have hSub : (E[i, j].submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    simp only [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.single_apply_same]
    exact one_ne_zero
  have hRankLower : 1 ≤ E[i, j].rank := by
    have hr := Matrix.rank_of_det_ne_zero hSub
    simpa only [hr, Fintype.card_fin] using
      Matrix.rank_submatrix_le E[i, j] (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hRankUpper : E[i, j].rank ≤ 1 := by rw [hFactor]; exact Matrix.rank_vecMulVec_le _ _
  exact ⟨Matrix.trace_single_eq_of_ne i j 1 hij, le_antisymm hRankUpper hRankLower,
    Matrix.single_mul_single_of_ne 1 i j i hij.symm 1⟩

theorem traceZeroEvenElementaryRootLine433 [Fintype k] {m : ℕ}
    (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0) (hm : 2 ≤ m)
    (hcard : m + 2 < Fintype.card k) (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) (i j : I) (hij : i ≠ j) :
    ∃ a : k, B (traceZeroElementaryMatrix433 i j hij) = a • q E[i, j] := by
  obtain ⟨l, hli, hlj⟩ := matrix_exists_third_index433 hn hij
  let N := traceZeroElementaryMatrix433 (k := k) i j hij
  let P := traceZeroElementaryMatrix433 (k := k) l i hli
  let R := traceZeroElementaryMatrix433 (k := k) j l hlj.symm
  have hN : (N : Mat) ∈ traceZeroMatrixRoots I k := traceZeroElementaryMatrix_is_root433 i j hij
  have hP : (P : Mat) * (P : Mat) = 0 := Matrix.single_mul_single_of_ne 1 l i l hli.symm 1
  have hR : (R : Mat) * (R : Mat) = 0 := Matrix.single_mul_single_of_ne 1 j l j hlj 1
  have hPNP : (P : Mat) * (N : Mat) * (P : Mat) = 0 := by
    change E[l, i] * E[i, j] * E[l, i] = 0
    rw [Matrix.single_mul_single_same, one_mul, Matrix.single_mul_single_of_ne 1 l j l hlj.symm 1]
  have hRNR : (R : Mat) * (N : Mat) * (R : Mat) = 0 := by
    change E[j, l] * E[i, j] * E[j, l] = 0
    rw [Matrix.single_mul_single_of_ne 1 j l i hli 1, Matrix.zero_mul]
  exact traceZeroEvenFrameImage433 hij hli hlj h₂ (B N) (hB N hN)
    (traceZeroEvenSemilinearBracketTangent433 i hm hcard τ hτ B hB N P hN hP hPNP)
    (traceZeroEvenSemilinearBracketTangent433 i hm hcard τ hτ B hB N R hN hR hRNR)

#print axioms traceZeroElementaryMatrix_is_root433
#print axioms traceZeroEvenElementaryRootLine433

end LiftingAudit
