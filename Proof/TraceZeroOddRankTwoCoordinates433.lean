module

public import TraceZeroEvenElementaryRootLine433
public import FiniteFieldBoundedGrid433
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section


/-! Rank two coordinates for the odd-characteristic normal form. The
test curve is an actual elementary conjugate in the original space. -/

noncomputable section

namespace LiftingAudit

open Matrix Polynomial

set_option Elab.async false

variable {k : Type*} [Field k]

local notation "Mat" => Matrix (Fin 2) (Fin 2) k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k (Fin 2)
local notation "q" => Submodule.mkQ (traceZeroScalarLine k (Fin 2))

def rankTwoTraceDiagonal433 : sl :=
  ⟨!![1, 0; 0, -1], by
    change (!![1, 0; 0, -1] : Mat).trace = 0
    rw [Matrix.trace_fin_two]
    exact add_neg_cancel (1 : k)⟩

abbrev rankTwoTraceUpper433 : sl := traceZeroElementaryMatrix433 0 1 (by decide)

abbrev rankTwoTraceLower433 : sl := traceZeroElementaryMatrix433 1 0 (by decide)

def rankTwoTraceCurve433 (t : k) : sl :=
  t • rankTwoTraceDiagonal433 + rankTwoTraceUpper433 - t ^ 2 • rankTwoTraceLower433

theorem rankTwoTraceCurve_matrix433 (t : k) :
    (rankTwoTraceCurve433 t : Mat) = !![t, 1; -(t ^ 2), -t] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change t * 1 + 0 - t ^ 2 * 0 = t
    ring
  · change t * 0 + 1 - t ^ 2 * 0 = 1
    ring
  · change t * 0 + 0 - t ^ 2 * 1 = -(t ^ 2)
    ring
  · change t * (-1) + 0 - t ^ 2 * 0 = -t
    ring

theorem rankTwoTraceCurve_root433 (t : k) : (rankTwoTraceCurve433 t : Mat) ∈ traceZeroMatrixRoots (Fin 2) k := by
  let P : Mat := ↑(rankTwoTraceLower433 (k := k))
  let N : Mat := ↑(rankTwoTraceUpper433 (k := k))
  have hP : P * P = 0 := Matrix.single_mul_single_of_ne 1 1 0 1 (by decide) 1
  have hN : N ∈ traceZeroMatrixRoots (Fin 2) k := traceZeroElementaryMatrix_is_root433 0 1 (by decide)
  have hConj : ((1 : Mat) + (-t) • P) * N * (1 - (-t) • P) = (rankTwoTraceCurve433 t : Mat) := by
    rw [rankTwoTraceCurve_matrix433]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    · change ((1 + (-t) * 0) * 0 + (0 + (-t) * 0) * 0) * (1 - (-t) * 0) +
        ((1 + (-t) * 0) * 1 + (0 + (-t) * 0) * 0) * (0 - (-t) * 1) = t
      ring
    · change ((1 + (-t) * 0) * 0 + (0 + (-t) * 0) * 0) * (0 - (-t) * 0) +
        ((1 + (-t) * 0) * 1 + (0 + (-t) * 0) * 0) * (1 - (-t) * 0) = 1
      ring
    · change ((0 + (-t) * 1) * 0 + (1 + (-t) * 0) * 0) * (1 - (-t) * 0) +
        ((0 + (-t) * 1) * 1 + (1 + (-t) * 0) * 0) * (0 - (-t) * 1) = -(t ^ 2)
      ring
    · change ((0 + (-t) * 1) * 0 + (1 + (-t) * 0) * 0) * (0 - (-t) * 0) +
        ((0 + (-t) * 1) * 1 + (1 + (-t) * 0) * 0) * (1 - (-t) * 0) = -t
      ring
  rw [← hConj]
  exact traceZeroTransvectionPreservesRoot433 P N hP hN (-t)

theorem rankTwoTraceCoordinates433 (X : sl) :
    X = (X : Mat) 0 0 • rankTwoTraceDiagonal433 + (X : Mat) 0 1 • rankTwoTraceUpper433 +
      (X : Mat) 1 0 • rankTwoTraceLower433 := by
  have hd : (X : Mat) 1 1 = -(X : Mat) 0 0 := by
    have h : (X : Mat) 0 0 + (X : Mat) 1 1 = 0 := by
      have ht : (X : Mat).trace = 0 := X.property
      rwa [Matrix.trace_fin_two] at ht
    exact eq_neg_of_add_eq_zero_right h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change (X : Mat) 0 0 = (X : Mat) 0 0 * 1 + (X : Mat) 0 1 * 0 + (X : Mat) 1 0 * 0
    ring
  · change (X : Mat) 0 1 = (X : Mat) 0 0 * 0 + (X : Mat) 0 1 * 1 + (X : Mat) 1 0 * 0
    ring
  · change (X : Mat) 1 0 = (X : Mat) 0 0 * 0 + (X : Mat) 0 1 * 0 + (X : Mat) 1 0 * 1
    ring
  · change (X : Mat) 1 1 = (X : Mat) 0 0 * (-1) + (X : Mat) 0 1 * 0 + (X : Mat) 1 0 * 0
    rw [hd]
    ring

theorem rankTwoTraceQuotient_eq_of_coordinates433 (A B : Mat)
    (hd : A 0 0 - A 1 1 = B 0 0 - B 1 1) (hb : A 0 1 = B 0 1) (hc : A 1 0 = B 1 0) :
    q A = q B := by
  have hS : A - B = (A 0 0 - B 0 0) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply, Matrix.smul_apply, hb, hc]
    linear_combination -hd
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero (traceZeroScalarLine k (Fin 2))).mpr
    (Submodule.mem_span_singleton.mpr ⟨_, hS.symm⟩)

theorem rankTwoTraceCurve_pair433 (A : Mat) (t : k) :
    ((rankTwoTraceCurve433 t : Mat) * A).trace =
      t * (A 0 0 - A 1 1) + A 1 0 - t ^ 2 * A 0 1 := by
  rw [rankTwoTraceCurve_matrix433]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  change t * A 0 0 + 1 * A 1 0 + ((-(t ^ 2)) * A 0 1 + (-t) * A 1 1) = _
  ring

theorem finiteFieldCubicCoefficientsZero433 [Fintype k] (hk : 4 ≤ Fintype.card k) (a b c : k)
    (h : ∀ t : k, a * t + b * t ^ 2 + c * t ^ 3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let P : k[X] := monomial 1 a + monomial 2 b + monomial 3 c
  have hd : P.natDegree ≤ 3 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_monomial_le _).trans (by decide)
      · exact (Polynomial.natDegree_monomial_le _).trans (by decide)
    · exact Polynomial.natDegree_monomial_le _
  have hp (t : k) : P.eval t = 0 := by
    simpa only [P, Polynomial.eval_add, Polynomial.eval_monomial, pow_one] using h t
  have hz := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := id) Function.injective_id hp (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simpa [P, Polynomial.coeff_monomial] using congrArg (fun f : k[X] => f.coeff 1) hz
  · simpa [P, Polynomial.coeff_monomial] using congrArg (fun f : k[X] => f.coeff 2) hz
  · simpa [P, Polynomial.coeff_monomial] using congrArg (fun f : k[X] => f.coeff 3) hz

#print axioms rankTwoTraceCurve_root433
#print axioms rankTwoTraceCoordinates433
#print axioms rankTwoTraceQuotient_eq_of_coordinates433
#print axioms rankTwoTraceCurve_pair433
#print axioms finiteFieldCubicCoefficientsZero433

end LiftingAudit
