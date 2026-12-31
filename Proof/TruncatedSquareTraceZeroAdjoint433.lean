module

public import TruncatedSquareScalarAdjointCoordinates433
public import TraceZeroJetCrossTwist433
public import Mathlib.Tactic.Abel

@[expose] public section


/-! Conjugation on the original trace-zero matrices modulo t², expressed
in the two matrix coefficients of the manuscript's primal jet. -/

noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix Polynomial

set_option autoImplicit false
set_option Elab.async false

variable (k I : Type*) [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Mat₂" => Matrix I I (Square k)
local notation "jet" => matrixOfSquareCoefficients k I
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

omit [DecidableEq I] in
theorem matrixOfSquareCoefficients_trace433 (A B : Mat) :
    (jet A B).trace = squareOfCoefficients k A.trace B.trace := by
  apply square_ext k
  intro n
  fin_cases n
  · change squareCoeff k 0 (∑ i, squareOfCoefficients k (A i i) (B i i)) =
      squareCoeff k 0 (squareOfCoefficients k A.trace B.trace)
    rw [map_sum, squareCoeff_ofCoefficients_zero]
    exact Finset.sum_congr rfl (fun i _ => squareCoeff_ofCoefficients_zero k (A i i) (B i i))
  · change squareCoeff k 1 (∑ i, squareOfCoefficients k (A i i) (B i i)) =
      squareCoeff k 1 (squareOfCoefficients k A.trace B.trace)
    rw [map_sum, squareCoeff_ofCoefficients_one]
    exact Finset.sum_congr rfl (fun i _ => squareCoeff_ofCoefficients_one k (A i i) (B i i))

omit [DecidableEq I] in
theorem squareMatrix_trace_zero_iff_coefficients_trace_zero433 (Z : Mat₂) :
    Z.trace = 0 ↔ (coeff₀ Z).trace = 0 ∧ (coeff₁ Z).trace = 0 := by
  have hZ : jet (coeff₀ Z) (coeff₁ Z) = Z := by
    apply squareMatrixCoefficients_ext k I
    · exact mapSquareCoeff_zero_matrixOf k I (coeff₀ Z) (coeff₁ Z)
    · exact mapSquareCoeff_one_matrixOf k I (coeff₀ Z) (coeff₁ Z)
  have hTrace : Z.trace = squareOfCoefficients k (coeff₀ Z).trace (coeff₁ Z).trace :=
    (congrArg Matrix.trace hZ.symm).trans (matrixOfSquareCoefficients_trace433 k I _ _)
  rw [hTrace]
  constructor
  · intro h
    exact ⟨by simpa only [squareCoeff_ofCoefficients_zero, map_zero] using congrArg (squareCoeff k 0) h,
      by simpa only [squareCoeff_ofCoefficients_one, map_zero] using congrArg (squareCoeff k 1) h⟩
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁]
    simp [squareOfCoefficients]

theorem squareMatrixAdjoint_originalJet433 (g : GL I (Square k)) (s : GL I k) (c A B : Mat)
    (hg : g.val = jet s.val (c * s.val)) :
    g.val * jet A B * g⁻¹.val =
      jet (traceZeroMatrixConj433 s A)
        (traceZeroMatrixConj433 s B +
          (c * traceZeroMatrixConj433 s A - traceZeroMatrixConj433 s A * c)) := by
  let X := traceZeroMatrixConj433 s A
  let Y := traceZeroMatrixConj433 s B
  have hXs : X * s.val = s.val * A := by
    change s.val * A * s⁻¹.val * s.val = s.val * A
    rw [mul_assoc (s.val * A), show s⁻¹.val * s.val = 1 from s.inv_val, mul_one]
  have hYs : Y * s.val = s.val * B := by
    change s.val * B * s⁻¹.val * s.val = s.val * B
    rw [mul_assoc (s.val * B), show s⁻¹.val * s.val = 1 from s.inv_val, mul_one]
  have hFirst : X * (c * s.val) + (Y + (c * X - X * c)) * s.val =
      s.val * B + (c * s.val) * A := by
    rw [add_mul, sub_mul, hYs, mul_assoc c X s.val, hXs, mul_assoc X c s.val,
      ← mul_assoc c s.val A]
    abel
  have hMove : g.val * jet A B = jet X (Y + (c * X - X * c)) * g.val := by
    rw [hg, matrixOfSquareCoefficients_mul, matrixOfSquareCoefficients_mul, hXs, hFirst]
  calc
    g.val * jet A B * g⁻¹.val = (jet X (Y + (c * X - X * c)) * g.val) * g⁻¹.val :=
      congrArg (· * g⁻¹.val) hMove
    _ = jet X (Y + (c * X - X * c)) := by
      rw [mul_assoc, show g.val * g⁻¹.val = 1 from g.val_inv, mul_one]

theorem squareMatrixAdjoint_traceZeroJet433 (g : GL I (Square k)) (s : GL I k) (c : Mat)
    (hg : g.val = jet s.val (c * s.val)) (x : sl × sl) :
    let y := traceZeroActualJetAction433 s c x
    g.val * jet x.1.val x.2.val * g⁻¹.val = jet y.1.val y.2.val :=
  squareMatrixAdjoint_originalJet433 k I g s c x.1.val x.2.val hg

#print axioms squareMatrix_trace_zero_iff_coefficients_trace_zero433
#print axioms squareMatrixAdjoint_originalJet433
#print axioms squareMatrixAdjoint_traceZeroJet433

end TruncatedPolynomialCube433
