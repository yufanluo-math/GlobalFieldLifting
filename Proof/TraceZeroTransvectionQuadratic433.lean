module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Quadratic conjugation by a square-zero direction, with all three
linear coefficients acting on the original trace-zero subspace. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

def traceZeroConjugationCoefficient433 (P : Mat) (hP : P * P = 0) :
    Fin 3 → sl →ₗ[k] sl := by
  let L := LinearMap.mulLeft k P
  let R := LinearMap.mulRight k P
  let c₁ : sl →ₗ[k] sl := ((L - R).comp (sl).subtype).codRestrict sl (by
    intro X
    change (P * (X : Mat) - (X : Mat) * P).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])
  let c₂ : sl →ₗ[k] sl := ((-(R.comp L)).comp (sl).subtype).codRestrict sl (by
    intro X
    change (-(P * (X : Mat) * P)).trace = 0
    rw [Matrix.trace_neg, Matrix.trace_mul_cycle, hP, zero_mul, Matrix.trace_zero, neg_zero])
  exact ![LinearMap.id, c₁, c₂]

theorem matrixSquareZeroTransvectionInverse433 (P : Mat) (hP : P * P = 0) (t : k) :
    ((1 : Mat) + t • P) * (1 - t • P) = 1 := by
  simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    hP, smul_zero]
  abel

theorem traceZeroConjugationCoefficient_eval433 (P : Mat) (hP : P * P = 0)
    (X : sl) (t : k) :
    ((1 : Mat) + t • P) * (X : Mat) * (1 - t • P) =
      ∑ i : Fin 3, t ^ i.val • (traceZeroConjugationCoefficient433 P hP i X : Mat) := by
  rw [Fin.sum_univ_three]
  change ((1 : Mat) + t • P) * (X : Mat) * (1 - t • P) =
    t ^ (0 : ℕ) • (X : Mat) + t ^ (1 : ℕ) • (P * (X : Mat) - (X : Mat) * P) +
      t ^ (2 : ℕ) • (-(P * (X : Mat) * P))
  simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_sub, smul_smul, pow_zero, pow_one, pow_two, one_smul, smul_neg]
  abel

#print axioms matrixSquareZeroTransvectionInverse433
#print axioms traceZeroConjugationCoefficient_eval433

end LiftingAudit
