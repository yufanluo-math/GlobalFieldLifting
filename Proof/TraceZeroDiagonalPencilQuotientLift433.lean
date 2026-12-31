module

public import TraceZeroDiagonalPencilLine433
public import TraceZeroPencilCoefficientCoherence433

@[expose] public section


/-! An index outside the two-by-two root block fixes one representative
of the diagonal input for every parameter of the original pencil. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZeroDiagonalLine_ofQuotientPencil433 (hk : 4 ≤ Fintype.card k)
    (i j r : I) (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j) (b d : k) (U : Mat)
    (h : ∀ t : k, q (b • E[i, j] + t • U - t ^ 2 • (d • E[j, i])) ∈
      (traceZeroScalarQuotientBracket (traceZeroDiagonalPencil433 i j hij t : Mat)).range) :
    ∃ c : k, q U = q (c • (E[i, i] - E[j, j])) ∧ 2 * c = b + d := by
  let U₀ := U - U r r • (1 : Mat)
  have hRaw (t : k) : ∃ W : Mat, b • E[i, j] + t • U₀ - t ^ 2 • (d • E[j, i]) =
      B[(traceZeroDiagonalPencil433 i j hij t : Mat), W] := by
    let N := (traceZeroDiagonalPencil433 i j hij t : Mat)
    obtain ⟨W, c, hW⟩ := traceZeroQuotientBracket_lift433 N _ (h t)
    have hNW : B[N, W] r r = 0 :=
      (traceZeroDiagonalPencil_bracketOffBlock433 i j hij t W).2.2 r r hri hrj hri hrj
    have he₁ : E[i, j] r r = 0 := Matrix.single_apply_of_row_ne hri.symm j r (1 : k)
    have he₂ : E[j, i] r r = 0 := Matrix.single_apply_of_row_ne hrj.symm i r (1 : k)
    have hc : t * U r r = c := by
      simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        he₁, he₂, hNW, Matrix.one_apply_eq, mul_zero, mul_one, zero_add, sub_zero]
        using congrArg (fun A : Mat => A r r) hW
    refine ⟨W, ?_⟩
    calc
      b • E[i, j] + t • U₀ - t ^ 2 • (d • E[j, i]) =
          (b • E[i, j] + t • U - t ^ 2 • (d • E[j, i])) - c • (1 : Mat) := by
        dsimp only [U₀]
        rw [smul_sub, smul_smul, hc]
        abel
      _ = B[N, W] := by rw [hW, add_sub_cancel_right]
  obtain ⟨c, hU₀, hc⟩ := traceZeroDiagonalLine_ofRawPencil433 hk i j hij b d U₀ hRaw
  have hqScalar : q (U r r • (1 : Mat)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k I)).mpr
    exact Submodule.mem_span_singleton.mpr ⟨U r r, rfl⟩
  have hUq := congrArg q hU₀
  change q (U - U r r • (1 : Mat)) = q (c • (E[i, i] - E[j, j])) at hUq
  rw [map_sub, hqScalar, sub_zero] at hUq
  exact ⟨c, hUq, hc⟩

theorem traceZeroDiagonalLine_ofTangency433 (hk : 4 ≤ Fintype.card k) (T : sl →ₗ[k] Q)
    (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (i j r : I) (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j) (b d : k)
    (hb : T (traceZeroElementaryMatrix433 i j hij) = q (b • E[i, j]))
    (hd : T (traceZeroElementaryMatrix433 j i hij.symm) = q (d • E[j, i])) :
    ∃ c : k, T (traceZeroDiagonalDifference433 i j) = q (c • (E[i, i] - E[j, j])) ∧
      2 * c = b + d := by
  obtain ⟨U, hU⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I)
    (T (traceZeroDiagonalDifference433 i j))
  have hqU : q U = T (traceZeroDiagonalDifference433 i j) := hU
  have h (t : k) : q (b • E[i, j] + t • U - t ^ 2 • (d • E[j, i])) ∈
      (traceZeroScalarQuotientBracket (traceZeroDiagonalPencil433 i j hij t : Mat)).range := by
    have hZ : T (traceZeroDiagonalPencil433 i j hij t) =
        q (b • E[i, j] + t • U - t ^ 2 • (d • E[j, i])) := by
      simp only [traceZeroDiagonalPencil433, map_sub, map_add, map_smul, hb, hd, hqU]
    exact hZ ▸ hT _ (traceZeroDiagonalPencil_is_root433 i j hij t)
  obtain ⟨c, hc, hsum⟩ := traceZeroDiagonalLine_ofQuotientPencil433 hk i j r hij hri hrj b d U h
  exact ⟨c, hqU.symm.trans hc, hsum⟩

#print axioms traceZeroDiagonalLine_ofQuotientPencil433
#print axioms traceZeroDiagonalLine_ofTangency433

end LiftingAudit
