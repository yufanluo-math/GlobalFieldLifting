module

public import TraceZeroTransvectionQuadratic433

@[expose] public section


/-! A subspace stable under the two elementary conjugations with
parameters 1 and -1 contains the linear and quadratic coefficients. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

theorem traceZeroStableSquareZeroCoefficients433
    (S : Submodule k Mat) (h₂ : (2 : k) ≠ 0) (P : Mat) (hP : P * P = 0)
    (X : sl) (hX : (X : Mat) ∈ S)
    (hplus : ((1 : Mat) + P) * (X : Mat) * (1 - P) ∈ S)
    (hminus : ((1 : Mat) - P) * (X : Mat) * (1 + P) ∈ S) :
    P * (X : Mat) - (X : Mat) * P ∈ S ∧ P * (X : Mat) * P ∈ S := by
  let A := P * (X : Mat) - (X : Mat) * P
  let B := P * (X : Mat) * P
  have hEval (t : k) :
      ((1 : Mat) + t • P) * (X : Mat) * (1 - t • P) = (X : Mat) + t • A - t ^ 2 • B := by
    rw [traceZeroConjugationCoefficient_eval433 P hP X t, Fin.sum_univ_three]
    change t ^ (0 : ℕ) • (X : Mat) + t ^ (1 : ℕ) • A + t ^ (2 : ℕ) • (-B) = _
    simp only [pow_zero, pow_one, one_smul, smul_neg, sub_eq_add_neg]
  have hu : (X : Mat) + A - B ∈ S := by
    have h := hEval 1
    simp only [one_smul, one_pow] at h
    rw [← h]
    exact hplus
  have hv : (X : Mat) - A - B ∈ S := by
    have h := hEval (-1)
    simp only [neg_smul, one_smul, sub_neg_eq_add, neg_one_sq, ← sub_eq_add_neg] at h
    rw [← h]
    simpa only [sub_eq_add_neg] using hminus
  have hA : (2 : k) • A ∈ S := by
    rw [two_smul, show A + A = ((X : Mat) + A - B) - ((X : Mat) - A - B) by abel]
    exact S.sub_mem hu hv
  have hB : (2 : k) • B ∈ S := by
    rw [two_smul, show B + B = ((X : Mat) + X) - (((X : Mat) + A - B) + ((X : Mat) - A - B)) by abel]
    exact S.sub_mem (S.add_mem hX hX) (S.add_mem hu hv)
  constructor
  · simpa only [smul_smul, inv_mul_cancel₀ h₂, one_smul] using S.smul_mem (2 : k)⁻¹ hA
  · simpa only [smul_smul, inv_mul_cancel₀ h₂, one_smul] using S.smul_mem (2 : k)⁻¹ hB

#print axioms traceZeroStableSquareZeroCoefficients433

end LiftingAudit
