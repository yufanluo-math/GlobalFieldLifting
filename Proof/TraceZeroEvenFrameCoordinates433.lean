module

public import TraceZeroScalarBracketCentralizer433
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Coordinate calculation for the two actual transvections in a root
frame. The two tangent constraints are interpreted modulo the same
scalar matrices as in the manuscript. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)

private theorem bracket_adjustedOff433 (i j a b : I) (ha : a ≠ i) (hb : b ≠ j)
    (hab : a ≠ b) (A : Mat) (c : k) :
    (E[i, j] * A - A * E[i, j] + c • (1 : Mat)) a b = 0 := by
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.single_mul_apply_of_ne 1 i j a b ha,
    Matrix.mul_single_apply_of_ne 1 i j a b hb]
  simp only [sub_self, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero, add_zero]

private theorem bracket_adjustedDiag433 (i j : I) (hij : i ≠ j) (A : Mat) (c : k)
    (h₂ : (2 : k) = 0) :
    (E[i, j] * A - A * E[i, j] + c • (1 : Mat)) i i +
      (E[i, j] * A - A * E[i, j] + c • (1 : Mat)) j j = 0 := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_same, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    one_mul, mul_one]
  rw [Matrix.mul_single_apply_of_ne 1 i j i i hij, Matrix.single_mul_apply_of_ne 1 i j j j hij.symm,
    sub_zero, zero_sub]
  calc
    A j i + c + (-A j i + c) = c + c := by abel
    _ = 0 := by rw [← two_mul, h₂, zero_mul]

theorem traceZeroEvenFrameCoordinates433 {i j l : I} (hij : i ≠ j) (hli : l ≠ i)
    (hlj : l ≠ j) (h₂ : (2 : k) = 0) (Z A U V : Mat) (c d : k)
    (hZ : Z = E[i, j] * A - A * E[i, j])
    (hU : E[l, i] * Z - Z * E[l, i] = E[i, j] * U - U * E[i, j] + c • (1 : Mat))
    (hV : E[j, l] * Z - Z * E[j, l] = E[i, j] * V - V * E[i, j] + d • (1 : Mat)) :
    Z = Z i j • E[i, j] := by
  have hOff (a b : I) (ha : a ≠ i) (hb : b ≠ j) : Z a b = 0 := by
    rw [hZ, Matrix.sub_apply, Matrix.single_mul_apply_of_ne 1 i j a b ha,
      Matrix.mul_single_apply_of_ne 1 i j a b hb, sub_self]
  have hZi : Z i i = 0 := by
    have h := congrArg (fun T : Mat => T l i) hU
    simpa only [Matrix.sub_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same,
      one_mul, mul_one, hOff l l hli hlj, sub_zero,
      bracket_adjustedOff433 i j l i hli hij hli U c] using h
  have hZj : Z j j = 0 := by
    have h := bracket_adjustedDiag433 i j hij A 0 h₂
    have hz : Z i i + Z j j = 0 := by simpa only [zero_smul, add_zero, ← hZ] using h
    rwa [hZi, zero_add] at hz
  have hRow (b : I) (hb : b ≠ j) : Z i b = 0 := by
    by_cases hbi : b = i
    · simpa only [hbi] using hZi
    by_cases hbl : b = l
    · subst b
      have h := congrArg (fun T : Mat => T i i + T j j) hU
      have hzero : -(Z i l) = 0 := by
        simpa only [bracket_adjustedDiag433 i j hij U c h₂, Matrix.sub_apply,
          Matrix.single_mul_apply_of_ne 1 l i i i hli.symm Z,
          Matrix.single_mul_apply_of_ne 1 l i j j hlj.symm Z, Matrix.mul_single_apply_same,
          Matrix.mul_single_apply_of_ne 1 l i j j hij.symm Z, mul_one, zero_sub, sub_self, add_zero] using h
      exact neg_eq_zero.mp hzero
    · have h := congrArg (fun T : Mat => T l b) hU
      simpa only [Matrix.sub_apply, Matrix.single_mul_apply_same, one_mul,
        Matrix.mul_single_apply_of_ne 1 l i l b hbi Z, sub_zero,
        bracket_adjustedOff433 i j l b hli hb (Ne.symm hbl) U c] using h
  have hCol (a : I) (ha : a ≠ i) : Z a j = 0 := by
    by_cases haj : a = j
    · simpa only [haj] using hZj
    by_cases hal : a = l
    · subst a
      have h := congrArg (fun T : Mat => T i i + T j j) hV
      simpa only [bracket_adjustedDiag433 i j hij V d h₂, Matrix.sub_apply,
        Matrix.single_mul_apply_of_ne 1 j l i i hij Z, Matrix.single_mul_apply_same,
        Matrix.mul_single_apply_of_ne 1 j l i i hli.symm Z,
        Matrix.mul_single_apply_of_ne 1 j l j j hlj.symm Z, one_mul, sub_zero, zero_add] using h
    · have h := congrArg (fun T : Mat => T a l) hV
      have hz : -(Z a j) = 0 := by
        simpa only [Matrix.sub_apply, Matrix.single_mul_apply_of_ne 1 j l a l haj Z,
          Matrix.mul_single_apply_same, mul_one, zero_sub,
          bracket_adjustedOff433 i j a l ha hlj hal V d] using h
      exact neg_eq_zero.mp hz
  ext a b
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one]
    · simp [hRow b hb, Matrix.single, Ne.symm hb]
  · by_cases hb : b = j
    · subst b
      simp [hCol a ha, Matrix.single, Ne.symm ha]
    · simp [hOff a b ha hb, Matrix.single, Ne.symm ha]

private theorem tangent_representative_adjusted433 (P N Z : Mat)
    (h : traceZeroScalarQuotientBracket P (q Z) ∈ (traceZeroScalarQuotientBracket N).range) :
    ∃ U : Mat, ∃ c : k, P * Z - Z * P = N * U - U * N + c • (1 : Mat) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) u
  change q (N * U - U * N) = q (P * Z - Z * P) at hu
  have hz : q ((P * Z - Z * P) - (N * U - U * N)) = 0 := by
    rw [map_sub, hu, sub_self]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k I)).mp hz)
  refine ⟨U, c, ?_⟩
  exact (sub_eq_iff_eq_add.mp hc.symm).trans (add_comm _ _)

theorem traceZeroEvenFrameImage433 {i j l : I} (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (h₂ : (2 : k) = 0) (z : Q)
    (hz : z ∈ (traceZeroScalarQuotientBracket E[i, j]).range)
    (hU : traceZeroScalarQuotientBracket E[l, i] z ∈ (traceZeroScalarQuotientBracket E[i, j]).range)
    (hV : traceZeroScalarQuotientBracket E[j, l] z ∈ (traceZeroScalarQuotientBracket E[i, j]).range) :
    ∃ a : k, z = a • q E[i, j] := by
  obtain ⟨y, rfl⟩ := hz
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) y
  let Z := E[i, j] * A - A * E[i, j]
  obtain ⟨U, c, hu⟩ := tangent_representative_adjusted433 E[l, i] E[i, j] Z hU
  obtain ⟨V, d, hv⟩ := tangent_representative_adjusted433 E[j, l] E[i, j] Z hV
  refine ⟨Z i j, ?_⟩
  change q Z = Z i j • q E[i, j]
  rw [← map_smul]
  exact congrArg q (traceZeroEvenFrameCoordinates433 hij hli hlj h₂ Z A U V c d rfl hu hv)

#print axioms traceZeroEvenFrameCoordinates433
#print axioms traceZeroEvenFrameImage433

end LiftingAudit
