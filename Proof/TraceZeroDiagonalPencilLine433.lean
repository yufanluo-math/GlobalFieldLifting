module

public import TraceZeroDiagonalPencil433
public import TraceZeroOddRankTwoCoordinates433

@[expose] public section


/-! After the elementary values are diagonalized, the native quadratic
root pencil forces the corresponding diagonal difference to be an
eigenline as well. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

private theorem traceZeroPencilRatio_zero433 (hk : 3 ≤ Fintype.card k) (x y : k)
    (h : ∀ t : k, t ≠ 0 → x = t * y) : x = 0 ∧ y = 0 := by
  classical
  obtain ⟨t, ht0, ht1⟩ := matrix_exists_third_index433 (I := k) hk (zero_ne_one : (0 : k) ≠ 1)
  have h₁ : x = y := by simpa only [one_mul] using h 1 one_ne_zero
  have ht : (t - 1) * y = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, ← h t ht0, h₁]
  have hy := (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr ht1)
  exact ⟨h₁.trans hy, hy⟩

theorem traceZeroDiagonalLine_ofRawPencil433 (hk : 4 ≤ Fintype.card k) (i j : I) (hij : i ≠ j)
    (b d : k) (U : Mat)
    (h : ∀ t : k, ∃ W : Mat, b • E[i, j] + t • U - t ^ 2 • (d • E[j, i]) =
      B[(traceZeroDiagonalPencil433 i j hij t : Mat), W]) :
    ∃ c : k, U = c • (E[i, i] - E[j, j]) ∧ 2 * c = b + d := by
  let Z (t : k) := b • E[i, j] + t • U - t ^ 2 • (d • E[j, i])
  have hZ (t : k) (a c : I) (h₁ : ¬ (i = a ∧ j = c)) (h₂ : ¬ (j = a ∧ i = c)) :
      Z t a c = t * U a c := by
    simp only [Z, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.single_apply_of_ne _ _ _ _ _ h₁, Matrix.single_apply_of_ne _ _ _ _ _ h₂,
      smul_eq_mul, mul_zero, zero_add, sub_zero]
  have hRow (r : I) (hri : r ≠ i) (hrj : r ≠ j) : U r i = 0 ∧ U r j = 0 := by
    apply traceZeroPencilRatio_zero433 (by omega)
    intro t ht
    obtain ⟨W, hW⟩ := h t
    change Z t = _ at hW
    have hv := (traceZeroDiagonalPencil_bracketOffBlock433 i j hij t W).1 r hri hrj
    rw [← hW, hZ t r i (fun e => hri e.1.symm) (fun e => hrj e.1.symm),
      hZ t r j (fun e => hri e.1.symm) (fun e => hrj e.1.symm)] at hv
    apply mul_left_cancel₀ ht
    exact hv
  have hCol (s : I) (hsi : s ≠ i) (hsj : s ≠ j) : U j s = 0 ∧ U i s = 0 := by
    have hh : U j s = 0 ∧ -(U i s) = 0 := by
      apply traceZeroPencilRatio_zero433 (by omega)
      intro t ht
      obtain ⟨W, hW⟩ := h t
      change Z t = _ at hW
      have hv := (traceZeroDiagonalPencil_bracketOffBlock433 i j hij t W).2.1 s hsi hsj
      rw [← hW, hZ t j s (fun e => hsj e.2.symm) (fun e => hsi e.2.symm),
        hZ t i s (fun e => hsj e.2.symm) (fun e => hsi e.2.symm)] at hv
      apply mul_left_cancel₀ ht
      rw [hv]
      ring
    exact ⟨hh.1, neg_eq_zero.mp hh.2⟩
  have hOff (r s : I) (hri : r ≠ i) (hrj : r ≠ j) (hsi : s ≠ i) (hsj : s ≠ j) : U r s = 0 := by
    obtain ⟨W, hW⟩ := h 1
    change Z 1 = _ at hW
    have hv := (traceZeroDiagonalPencil_bracketOffBlock433 i j hij 1 W).2.2 r s hri hrj hsi hsj
    rw [← hW, hZ 1 r s (fun e => hri e.1.symm) (fun e => hrj e.1.symm), one_mul] at hv
    exact hv
  have hUtrace : U.trace = 0 := by
    obtain ⟨W, hW⟩ := h 1
    change Z 1 = _ at hW
    calc
      _ = (Z 1).trace := by
        simp only [Z, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_single_eq_of_ne _ _ _ hij,
          Matrix.trace_single_eq_of_ne _ _ _ hij.symm, smul_zero, one_smul, zero_add, sub_zero]
      _ = 0 := by rw [hW, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hdiag : U j j = -(U i i) := by
    have hh : (∑ r : I, U r r) = ∑ r ∈ ({i, j} : Finset I), U r r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      have he : r ≠ i ∧ r ≠ j := by simpa using hr
      exact hOff r r he.1 he.2 he.1 he.2
    change (∑ r : I, U r r) = 0 at hUtrace
    rw [hh, Finset.sum_pair hij] at hUtrace
    exact eq_neg_of_add_eq_zero_right hUtrace
  have hpoly (t : k) : (U j i) * t + (U i i - U j j - b - d) * t ^ 2 + (-(U i j)) * t ^ 3 = 0 := by
    obtain ⟨W, hW⟩ := h t
    change Z t = _ at hW
    let N := (traceZeroDiagonalPencil433 i j hij t : Mat)
    have ht : (N * Z t).trace = 0 := by
      rw [hW, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_sub,
        Matrix.trace_mul_cycle N W N, sub_self]
    rw [traceZeroDiagonalPencil_tracePair433,
      hZ t i i (fun e => hij e.2.symm) (fun e => hij e.1.symm),
      hZ t j j (fun e => hij e.1) (fun e => hij e.2)] at ht
    simp only [Z, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply_same,
      Matrix.single_apply_of_row_ne hij j i (1 : k), Matrix.single_apply_of_row_ne hij.symm i j (1 : k),
      smul_eq_mul, mul_one, mul_zero, zero_add, sub_zero] at ht
    linear_combination ht
  obtain ⟨hji, hsum, hij₀⟩ := finiteFieldCubicCoefficientsZero433 hk _ _ _ hpoly
  refine ⟨U i i, ?_, ?_⟩
  · ext r s
    rw [Matrix.smul_apply, Matrix.sub_apply]
    by_cases hri : r = i
    · subst r
      by_cases hsi : s = i
      · subst s
        rw [Matrix.single_apply_same, Matrix.single_apply_of_row_ne hij.symm j i 1,
          sub_zero, smul_eq_mul, mul_one]
      · have hu : U i s = 0 := by
          by_cases hsj : s = j
          · subst s
            exact neg_eq_zero.mp hij₀
          · exact (hCol s hsi hsj).2
        rw [Matrix.single_apply_of_col_ne i i (Ne.symm hsi) 1,
          Matrix.single_apply_of_row_ne hij.symm j s 1, sub_self, smul_zero, hu]
    · by_cases hrj : r = j
      · subst r
        by_cases hsj : s = j
        · subst s
          rw [Matrix.single_apply_of_row_ne hij i j 1, Matrix.single_apply_same, zero_sub,
            smul_eq_mul, mul_neg, mul_one, hdiag]
        · have hu : U j s = 0 := by
            by_cases hsi : s = i
            · subst s
              exact hji
            · exact (hCol s hsi hsj).1
          rw [Matrix.single_apply_of_row_ne hij i s 1,
            Matrix.single_apply_of_col_ne j j (Ne.symm hsj) 1, sub_self, smul_zero, hu]
      · have hu : U r s = 0 := by
          by_cases hsi : s = i
          · subst s
            exact (hRow r hri hrj).1
          · by_cases hsj : s = j
            · subst s
              exact (hRow r hri hrj).2
            · exact hOff r s hri hrj hsi hsj
        rw [Matrix.single_apply_of_row_ne (Ne.symm hri) i s 1,
          Matrix.single_apply_of_row_ne (Ne.symm hrj) j s 1, sub_self, smul_zero, hu]
  · rw [hdiag] at hsum
    linear_combination hsum

#print axioms traceZeroDiagonalLine_ofRawPencil433

end LiftingAudit
