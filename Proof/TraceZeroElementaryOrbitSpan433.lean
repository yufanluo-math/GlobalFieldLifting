module

public import TraceZeroStableSquareZeroCoefficients433
public import Mathlib.Data.Matrix.Basis

@[expose] public section


/-! The span of the elementary conjugates of any nonzero square-zero
matrix contains the entire original trace-zero space in odd characteristic. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)

private theorem nonzeroSquareZero_offDiagonal433 {X : Mat} (hn : X ≠ 0) (hX : X * X = 0) :
    ∃ i j : I, i ≠ j ∧ X i j ≠ 0 := by
  by_contra h
  have hOff (i j : I) (hij : i ≠ j) : X i j = 0 := by
    by_contra hij'
    exact h ⟨i, j, hij, hij'⟩
  let d : I → k := fun i => X i i
  have hD : X = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [Matrix.diagonal_apply_ne _ hij, hOff i j hij]
  rw [hD, Matrix.diagonal_mul_diagonal] at hX
  have hd (i : I) : d i = 0 := by
    apply mul_self_eq_zero.mp
    have hi := congrArg (fun A : Mat => A i i) hX
    simpa using hi
  apply hn
  rw [hD, show d = 0 from funext hd]
  exact Matrix.diagonal_zero

theorem traceZeroElementaryStable_contains433 (i₀ : I) (h₂ : (2 : k) ≠ 0)
    (S : Submodule k Mat) (X : sl) (hX : (X : Mat) ∈ S) (hn : (X : Mat) ≠ 0)
    (hSq : (X : Mat) * (X : Mat) = 0)
    (hStable : ∀ i j : I, i ≠ j → ∀ Y : sl, (Y : Mat) ∈ S → ∀ t : k,
      ((1 : Mat) + t • E[i, j]) * (Y : Mat) * (1 - t • E[i, j]) ∈ S) : sl ≤ S := by
  have coeffs (i j : I) (hij : i ≠ j) (Y : sl) (hY : (Y : Mat) ∈ S) :
      E[i, j] * (Y : Mat) - (Y : Mat) * E[i, j] ∈ S ∧ E[i, j] * (Y : Mat) * E[i, j] ∈ S := by
    apply traceZeroStableSquareZeroCoefficients433 S h₂ (E[i, j])
      (Matrix.single_mul_single_of_ne 1 i j i hij.symm 1) Y hY
    · simpa only [one_smul] using hStable i j hij Y hY 1
    · simpa only [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add] using hStable i j hij Y hY (-1)
  obtain ⟨j, i, hji, hEntry⟩ := nonzeroSquareZero_offDiagonal433 hn hSq
  have hij := hji.symm
  have hSeed : E[i, j] ∈ S := by
    have hp := (coeffs i j hij X hX).2
    rw [Matrix.single_mul_mul_single, one_mul, mul_one] at hp
    simpa only [Matrix.smul_single, smul_eq_mul, inv_mul_cancel₀ hEntry] using
      S.smul_mem ((X : Mat) j i)⁻¹ hp
  let root (a b : I) (hab : a ≠ b) : sl := ⟨E[a, b], Matrix.trace_single_eq_of_ne _ _ _ hab⟩
  have hSwap : E[j, i] ∈ S := by
    have hp := (coeffs j i hji (root i j hij) hSeed).2
    change E[j, i] * E[i, j] * E[j, i] ∈ S at hp
    simpa only [Matrix.single_mul_single_same, one_mul] using hp
  have hRow (a b c : I) (hab : a ≠ b) (hcb : c ≠ b) (h : E[a, b] ∈ S) : E[c, b] ∈ S := by
    by_cases hca : c = a
    · simpa only [hca] using h
    · have hs := (coeffs c a hca (root a b hab) h).1
      change E[c, a] * E[a, b] - E[a, b] * E[c, a] ∈ S at hs
      have hZero : E[a, b] * E[c, a] = 0 := Matrix.single_mul_single_of_ne 1 a b c hcb.symm 1
      rwa [Matrix.single_mul_single_same, one_mul, hZero, sub_zero] at hs
  have hCol (a b c : I) (hab : a ≠ b) (hac : a ≠ c) (h : E[a, b] ∈ S) : E[a, c] ∈ S := by
    by_cases hbc : b = c
    · simpa only [hbc] using h
    · have hs := (coeffs b c hbc (root a b hab) h).1
      change E[b, c] * E[a, b] - E[a, b] * E[b, c] ∈ S at hs
      rw [Matrix.single_mul_single_of_ne 1 b c a hac.symm 1,
        Matrix.single_mul_single_same, one_mul, zero_sub, neg_mem_iff] at hs
      exact hs
  have hUnit (a b : I) (hab : a ≠ b) : E[a, b] ∈ S := by
    by_cases haj : a = j
    · subst a
      exact hCol j i b hji hab hSwap
    · exact hCol a j b haj hab (hRow i j a hij haj hSeed)
  have hDiag (a b : I) (hab : a ≠ b) : E[a, a] - E[b, b] ∈ S := by
    have hp := (coeffs a b hab (root b a hab.symm) (hUnit b a hab.symm)).1
    change E[a, b] * E[b, a] - E[b, a] * E[a, b] ∈ S at hp
    simpa only [Matrix.single_mul_single_same, one_mul] using hp
  have hAcross (Y : Mat) : Y - Matrix.single i₀ i₀ Y.trace ∈ S := by
    induction Y using Matrix.induction_on' with
    | h_zero => simp only [Matrix.trace_zero, Matrix.single_zero, sub_zero, S.zero_mem]
    | h_add Y Z hY hZ =>
      rw [Matrix.trace_add, Matrix.single_add, add_sub_add_comm]
      exact S.add_mem hY hZ
    | h_std_basis a b x =>
      by_cases hab : a = b
      · subst b
        rw [Matrix.trace_single_eq_same]
        by_cases ha : a = i₀
        · rw [ha, sub_self]
          exact S.zero_mem
        · simpa only [smul_sub, Matrix.smul_single, smul_eq_mul, mul_one] using
            S.smul_mem x (hDiag a i₀ ha)
      · rw [Matrix.trace_single_eq_of_ne _ _ _ hab, Matrix.single_zero, sub_zero]
        simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using S.smul_mem x (hUnit a b hab)
  intro Y hY
  have htr : Y.trace = 0 := hY
  simpa only [htr, Matrix.single_zero, sub_zero] using hAcross Y

#print axioms traceZeroElementaryStable_contains433

end LiftingAudit
