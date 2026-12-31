module

public import TraceZeroCoordinateBasis433
public import TraceZeroDiagonalPencil433
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Turn the common diagonal coefficient of the root pencils into a
diagonal commutator witness on the original trace-zero space. -/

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
local notation "B[" X "," Y "]" => (X * Y - Y * X)

omit [Fintype I] in
theorem traceZeroPencilBasepointWeights433 (o : I) (b : I → I → k) (μ : k)
    (hPair : ∀ i j, i ≠ j → b i j + b j i = 2 * μ)
    (hTriangle : ∀ i j r, i ≠ j → i ≠ r → j ≠ r → b i j + b j r - b i r = μ) :
    ∃ w : I → k, w o = 0 ∧ ∀ i j, i ≠ j → b i j = w j - w i + μ := by
  let w (i : I) := if i = o then 0 else b o i - μ
  refine ⟨w, if_pos rfl, ?_⟩
  intro i j hij
  by_cases hi : i = o
  · subst i
    simp [w, hij.symm]
  · by_cases hj : j = o
    · subst j
      simp only [w, if_pos rfl, if_neg hi]
      linear_combination hPair o i (Ne.symm hi)
    · simp only [w, if_neg hi, if_neg hj]
      linear_combination hTriangle o i j (Ne.symm hi) (Ne.symm hj) hij

omit [Fintype I] in
private theorem traceZeroCoordinate_single433 (o i j : I) (h : (i, j) ≠ (o, o))
    (rs : TraceZeroCoordinate433 o) :
    (Pi.single (⟨(i, j), h⟩ : TraceZeroCoordinate433 o) (1 : k) : TraceZeroCoordinate433 o → k) rs =
      E[i, j] rs.val.1 rs.val.2 := by
  by_cases he : (⟨(i, j), h⟩ : TraceZeroCoordinate433 o) = rs
  · subst rs
    rw [Pi.single_eq_same, Matrix.single_apply_same]
  · rw [Pi.single_eq_of_ne (Ne.symm he)]
    symm
    apply Matrix.single_apply_of_ne
    rintro ⟨hi, hj⟩
    exact he (Subtype.ext (Prod.ext hi hj))

theorem traceZeroCoordinateBasis_off_diagonal433 (o i j : I) (hij : i ≠ j) :
    traceZeroCoordinateBasis433 (k := k) o
      ⟨(i, j), fun h => hij ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)⟩ =
        traceZeroElementaryMatrix433 i j hij := by
  apply (traceZeroCoordinateEquiv433 o).injective
  rw [traceZeroCoordinateBasis_entry433]
  funext rs
  exact traceZeroCoordinate_single433 o i j _ rs

theorem traceZeroCoordinateBasis_diagonal433 (o i : I) (hi : i ≠ o) :
    traceZeroCoordinateBasis433 (k := k) o ⟨(i, i), fun h => hi (congrArg Prod.fst h)⟩ =
      traceZeroDiagonalDifference433 i o := by
  apply (traceZeroCoordinateEquiv433 o).injective
  rw [traceZeroCoordinateBasis_entry433]
  funext rs
  change (Pi.single (⟨(i, i), _⟩ : TraceZeroCoordinate433 o) (1 : k) : TraceZeroCoordinate433 o → k) rs =
    E[i, i] rs.val.1 rs.val.2 - E[o, o] rs.val.1 rs.val.2
  have hzero : E[o, o] rs.val.1 rs.val.2 = 0 := by
    apply Matrix.single_apply_of_ne
    rintro ⟨h₁, h₂⟩
    exact rs.property (Prod.ext h₁.symm h₂.symm)
  rw [hzero, sub_zero]
  exact traceZeroCoordinate_single433 o i i _ rs

theorem traceZeroPencilBasepointSynthesis433 (o : I) (T : sl →ₗ[k] Q) (b : I → I → k) (μ : k)
    (hPair : ∀ i j, i ≠ j → b i j + b j i = 2 * μ)
    (hTriangle : ∀ i j r, i ≠ j → i ≠ r → j ≠ r → b i j + b j r - b i r = μ)
    (hOff : ∀ i j (hij : i ≠ j), T (traceZeroElementaryMatrix433 i j hij) = q (b i j • E[i, j]))
    (hDiag : ∀ i : I, i ≠ o → T (traceZeroDiagonalDifference433 i o) = q (μ • (E[i, i] - E[o, o]))) :
    ∃ A : Mat, ∀ X : sl, T X = q (B[(X : Mat), A] + μ • (X : Mat)) := by
  obtain ⟨w, _, hw⟩ := traceZeroPencilBasepointWeights433 o b μ hPair hTriangle
  let A := Matrix.diagonal w
  have hBracketOff (i j : I) : B[E[i, j], A] = (w j - w i) • E[i, j] := by
    ext r s
    by_cases hr : i = r <;> by_cases hs : j = s <;>
      simp [A, Matrix.single, Matrix.smul_apply, hr, hs]
  have hComm (i : I) : E[i, i] * A = A * E[i, i] := by
    change E[i, i] * Matrix.diagonal w = Matrix.diagonal w * E[i, i]
    rw [← Matrix.diagonal_single, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    ext r
    exact mul_comm _ _
  have hBracketDiag (i : I) : B[E[i, i] - E[o, o], A] = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hComm i, hComm o, sub_self]
  let F : sl →ₗ[k] Q :=
    { toFun := fun X => q (B[(X : Mat), A] + μ • (X : Mat))
      map_add' := fun X Y => by
        change q (B[(X : Mat) + (Y : Mat), A] + μ • ((X : Mat) + (Y : Mat))) =
          q (B[(X : Mat), A] + μ • (X : Mat)) + q (B[(Y : Mat), A] + μ • (Y : Mat))
        rw [← map_add, Matrix.add_mul, Matrix.mul_add, smul_add]
        congr 1
        abel
      map_smul' := fun c X => by
        change q (B[c • (X : Mat), A] + μ • (c • (X : Mat))) =
          c • q (B[(X : Mat), A] + μ • (X : Mat))
        rw [← map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_add,
          smul_smul μ c, smul_smul c μ, mul_comm μ c] }
  have hBasis (rs : TraceZeroCoordinate433 o) :
      T (traceZeroCoordinateBasis433 o rs) = F (traceZeroCoordinateBasis433 o rs) := by
    rcases rs with ⟨⟨i, j⟩, hijBase⟩
    by_cases hij : i = j
    · subst j
      have hi : i ≠ o := fun hi => hijBase (Prod.ext hi hi)
      rw [traceZeroCoordinateBasis_diagonal433 o i hi]
      change T (traceZeroDiagonalDifference433 i o) = q (B[E[i, i] - E[o, o], A] + μ • (E[i, i] - E[o, o]))
      rw [hBracketDiag, zero_add]
      exact hDiag i hi
    · rw [traceZeroCoordinateBasis_off_diagonal433 o i j hij]
      change T (traceZeroElementaryMatrix433 i j hij) = q (B[E[i, j], A] + μ • E[i, j])
      rw [hBracketOff, ← add_smul, ← hw i j hij]
      exact hOff i j hij
  refine ⟨A, fun X => ?_⟩
  change T X = F X
  rw [← traceZeroCoordinateExpansion433 o X, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro rs _
  simp only [map_smul, hBasis]

#print axioms traceZeroPencilBasepointWeights433
#print axioms traceZeroCoordinateBasis_off_diagonal433
#print axioms traceZeroCoordinateBasis_diagonal433
#print axioms traceZeroPencilBasepointSynthesis433

end LiftingAudit
