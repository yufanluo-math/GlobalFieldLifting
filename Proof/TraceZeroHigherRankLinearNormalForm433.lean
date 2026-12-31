module

public import TraceZeroOffDiagonalSubtract433
public import TraceZeroDiagonalPencilQuotientLift433
public import TraceZeroTriangleTangencyInputs433
public import TraceZeroTriangleCoefficientCoherence433
public import TraceZeroPencilBasepointSynthesis433

@[expose] public section


/-! The native root-tangency condition gives the common bracket and
scalar on the entire original trace-zero module in rank at least three. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 850000

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroHigherRankLinearNormalForm433 (o : I) (hn : 3 ≤ Fintype.card I)
    (hk : 4 ≤ Fintype.card k) (T : sl →ₗ[k] Q)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) :
    ∃ A : Mat, ∃ a : k, ∀ X : sl, T X = q (B[(X : Mat), A] + a • (X : Mat)) := by
  classical
  obtain ⟨t, ht0, ht1⟩ := matrix_exists_third_index433 (I := k) (by omega) (zero_ne_one : (0 : k) ≠ 1)
  obtain ⟨A, b, hR, hb⟩ := traceZeroSubtractOffDiagonal433 T t ht0 ht1 hT
  let R := T - traceZeroBracketLinearInFirst433 A
  have hDiag (i j : I) : ∃ μ : k, ∀ hij : i ≠ j,
      R (traceZeroDiagonalDifference433 i j) = q (μ • (E[i, i] - E[j, j])) ∧
        2 * μ = b i j + b j i := by
    by_cases hij : i = j
    · exact ⟨0, fun h => (h hij).elim⟩
    · obtain ⟨r, hri, hrj⟩ := matrix_exists_third_index433 hn (show i ≠ j from hij)
      obtain ⟨μ, hμ, hSum⟩ := traceZeroDiagonalLine_ofTangency433 hk R hR
        i j r hij hri hrj (b i j) (b j i) (hb i j hij) (hb j i (Ne.symm hij))
      exact ⟨μ, fun _ => ⟨hμ, hSum⟩⟩
  choose μ hμ using hDiag
  have hPair (i j : I) (hij : i ≠ j) : b i j + b j i = 2 * μ i j := (hμ i j hij).2.symm
  have hLine (i j : I) (hij : i ≠ j) :
      R (traceZeroDiagonalDifference433 i j) = q (μ i j • (E[i, i] - E[j, j])) := (hμ i j hij).1
  have hTriangle := traceZeroTriangleEquation_ofTangency433 R b μ hR hb hLine hPair
  have hCycle := traceZeroTriangleCycle_ofTangency433 R b μ hR hb hLine
  have hThree := traceZeroTriangleCoefficientCoherence433 b μ hPair hTriangle hCycle
  have hNontrivial : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, hao⟩ := @exists_ne I hNontrivial o
  let scalar := μ o a
  have hO (i : I) (hio : i ≠ o) : μ o i = scalar := by
    by_cases hia : i = a
    · subst i
      rfl
    · exact (hThree o a i hao.symm hio.symm (Ne.symm hia)).2.1.symm
  have hConst (i j : I) (hij : i ≠ j) : μ i j = scalar := by
    by_cases hio : i = o
    · subst i
      exact hO j hij.symm
    · by_cases hjo : j = o
      · subst j
        obtain ⟨r, hro, hri⟩ := matrix_exists_third_index433 hn (Ne.symm hio)
        exact (hThree o i r (Ne.symm hio) hro.symm hri.symm).2.2.symm.trans (hO i hio)
      · exact (hThree o i j (Ne.symm hio) (Ne.symm hjo) hij).1.symm.trans (hO i hio)
  have hFinalPair (i j : I) (hij : i ≠ j) : b i j + b j i = 2 * scalar := by
    rw [hPair i j hij, hConst i j hij]
  have hFinalTriangle (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
      b i j + b j r - b i r = scalar :=
    (hTriangle i j r hij hir hjr).trans (hConst i j hij)
  have hFinalDiag (i : I) (hio : i ≠ o) :
      R (traceZeroDiagonalDifference433 i o) = q (scalar • (E[i, i] - E[o, o])) := by
    rw [hLine i o hio, hConst i o hio]
  obtain ⟨D, hD⟩ := traceZeroPencilBasepointSynthesis433 o R b scalar
    hFinalPair hFinalTriangle hb hFinalDiag
  refine ⟨A + D, scalar, ?_⟩
  intro X
  have h := hD X
  change T X - q (B[(X : Mat), A]) = q (B[(X : Mat), D] + scalar • (X : Mat)) at h
  calc
    T X = q (B[(X : Mat), D] + scalar • (X : Mat)) + q (B[(X : Mat), A]) :=
      sub_eq_iff_eq_add.mp h
    _ = q (B[(X : Mat), A + D] + scalar • (X : Mat)) := by
      rw [← map_add, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
      congr 1
      abel

#print axioms traceZeroHigherRankLinearNormalForm433

end LiftingAudit
