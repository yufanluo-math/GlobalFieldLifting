module

public import TraceZeroEvenElementaryRootZero433

@[expose] public section


/-! Elementary roots and a single conjugate for each diagonal
difference suffice to test the vanishing of the whole semilinear map. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)

theorem traceZeroEvenConjugateRootZero433 {m : ℕ}
    (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0) (hm : 2 ≤ m)
    (hcard : m + 2 < Fintype.card k) (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (L R : Mat) (hLR : L * R = 1) (hRL : R * L = 1) (i j : I) (hij : i ≠ j) :
    B (traceZeroFrameTraceMap433 L R hRL (traceZeroElementaryMatrix433 i j hij)) = 0 := by
  let B' : sl →ₛₗ[τ] Q := (traceZeroFrameQuotMap433 R L hRL).comp
    (B.comp (traceZeroFrameTraceMap433 L R hRL))
  have hB' : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B' X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range :=
    traceZeroFrame_tangentTransport433 τ B hB L R hLR hRL
  have hz := traceZeroEvenElementaryRootZero433 hn h₂ hm hcard τ hτ B' hB' i j hij
  have hc := congrArg (traceZeroFrameQuotMap433 L R hLR) hz
  change traceZeroFrameQuotMap433 L R hLR (traceZeroFrameQuotMap433 R L hRL
    (B (traceZeroFrameTraceMap433 L R hRL (traceZeroElementaryMatrix433 i j hij)))) =
      traceZeroFrameQuotMap433 L R hLR 0 at hc
  rwa [traceZeroFrame_quot_cancel433, map_zero] at hc

theorem traceZeroEvenSemilinear_zero433 {m : ℕ}
    (i₀ : I) (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0) (hm : 2 ≤ m)
    (hcard : m + 2 < Fintype.card k) (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) : B = 0 := by
  let H := (LinearMap.ker B).map (sl).subtype
  have hUnit (i j : I) (hij : i ≠ j) : E[i, j] ∈ H :=
    ⟨traceZeroElementaryMatrix433 i j hij,
      traceZeroEvenElementaryRootZero433 hn h₂ hm hcard τ hτ B hB i j hij, rfl⟩
  have hDiag (i j : I) (hij : i ≠ j) : E[i, i] - E[j, j] ∈ H := by
    let P := E[j, i]
    let L := (1 : Mat) - P
    let R := (1 : Mat) + P
    have hPP : P * P = 0 := Matrix.single_mul_single_of_ne 1 j i j hij 1
    have hRL : R * L = 1 := by
      simpa only [L, R, one_smul] using matrixSquareZeroTransvectionInverse433 P hPP 1
    have hLR : L * R = 1 := by
      simpa only [L, R, neg_smul, one_smul, sub_eq_add_neg, neg_neg] using
        matrixSquareZeroTransvectionInverse433 P hPP (-1)
    have hPX : P * E[i, j] = E[j, j] := by
      change E[j, i] * E[i, j] = E[j, j]
      rw [Matrix.single_mul_single_same, one_mul]
    have hXP : E[i, j] * P = E[i, i] := by
      change E[i, j] * E[j, i] = E[i, i]
      rw [Matrix.single_mul_single_same, one_mul]
    have hYP : E[j, j] * P = P := by
      change E[j, j] * E[j, i] = E[j, i]
      rw [Matrix.single_mul_single_same, one_mul]
    have hEq : L * E[i, j] * R - E[i, j] + P = E[i, i] - E[j, j] := by
      change ((1 : Mat) - P) * E[i, j] * (1 + P) - E[i, j] + P = _
      rw [Matrix.sub_mul, Matrix.one_mul, hPX, Matrix.mul_add, Matrix.mul_one,
        Matrix.sub_mul, hXP, hYP]
      abel
    have hConj : L * E[i, j] * R ∈ H :=
      ⟨traceZeroFrameTraceMap433 L R hRL (traceZeroElementaryMatrix433 i j hij),
        traceZeroEvenConjugateRootZero433 hn h₂ hm hcard τ hτ B hB L R hLR hRL i j hij, rfl⟩
    rw [← hEq]
    exact H.add_mem (H.sub_mem hConj (hUnit i j hij)) (hUnit j i hij.symm)
  have hAcross (Y : Mat) : Y - Matrix.single i₀ i₀ Y.trace ∈ H := by
    induction Y using Matrix.induction_on' with
    | h_zero => simp only [Matrix.trace_zero, Matrix.single_zero, sub_zero, H.zero_mem]
    | h_add Y Z hY hZ =>
      rw [Matrix.trace_add, Matrix.single_add, add_sub_add_comm]
      exact H.add_mem hY hZ
    | h_std_basis i j a =>
      by_cases hij : i = j
      · subst j
        rw [Matrix.trace_single_eq_same]
        by_cases hi : i = i₀
        · rw [hi, sub_self]
          exact H.zero_mem
        · simpa only [smul_sub, Matrix.smul_single, smul_eq_mul, mul_one] using
            H.smul_mem a (hDiag i i₀ hi)
      · rw [Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.single_zero, sub_zero]
        simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using H.smul_mem a (hUnit i j hij)
  ext X
  have htr : (X : Mat).trace = 0 := X.property
  have hX : (X : Mat) ∈ H := by simpa only [htr, Matrix.single_zero, sub_zero] using hAcross X
  obtain ⟨Y, hY, hYX⟩ := hX
  have he : Y = X := Subtype.ext hYX
  exact he ▸ hY

#print axioms traceZeroEvenConjugateRootZero433
#print axioms traceZeroEvenSemilinear_zero433

end LiftingAudit
