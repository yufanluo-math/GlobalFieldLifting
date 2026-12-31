module

public import NativeTraceZeroAdjointRep433
public import TruncatedSquareTraceZeroExact433
public import TruncatedSquareShearConjugation433

@[expose] public section


/-! The residual coefficient and normalized first coefficient of an
actual matrix modulo the square of the uniformizer. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433 GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1250000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "jet" => matrixOfSquareCoefficients k I
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I
local notation "res" => squareMatrixResidual433 k I
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

def squareNormalizedFirst433 (g : GL I (Square k)) : Mat :=
  coeff₁ g.val * (res g)⁻¹.val

theorem squareNormalizedFirst_coordinates433 (g : GL I (Square k)) :
    g.val = jet (res g).val (squareNormalizedFirst433 g * (res g).val) := by
  rw [squareNormalizedFirst433, mul_assoc, show (res g)⁻¹.val * (res g).val = 1 from
    (res g).inv_val, mul_one]
  apply squareMatrixCoefficients_ext k I
  · exact (mapSquareCoeff_zero_matrixOf k I (res g).val (coeff₁ g.val)).symm
  · exact (mapSquareCoeff_one_matrixOf k I (res g).val (coeff₁ g.val)).symm

theorem squareNormalizedFirst_mul433 (g h : GL I (Square k)) :
    squareNormalizedFirst433 (g * h) = squareNormalizedFirst433 g +
      traceZeroMatrixConj433 (res g) (squareNormalizedFirst433 h) := by
  let a := res g
  let b := res h
  let a₁ := coeff₁ g.val
  let b₁ := coeff₁ h.val
  have H : coeff₁ (g * h).val = a.val * b₁ + a₁ * b.val :=
    squareMatrixCoeff_one_mul k I g.val h.val
  rw [squareNormalizedFirst433, H, map_mul, _root_.mul_inv_rev]
  unfold squareNormalizedFirst433 traceZeroMatrixConj433
  change (a.val * b₁ + a₁ * b.val) * (b⁻¹.val * a⁻¹.val) =
    a₁ * a⁻¹.val + a.val * (b₁ * b⁻¹.val) * a⁻¹.val
  rw [add_mul, add_comm (a.val * b₁ * (b⁻¹.val * a⁻¹.val))]
  have hb : a₁ * b.val * (b⁻¹.val * a⁻¹.val) = a₁ * a⁻¹.val := by
    rw [mul_assoc a₁, ← mul_assoc b.val, show b.val * b⁻¹.val = 1 from b.val_inv, one_mul]
  rw [hb]
  simp only [mul_assoc]

theorem nativeSquareTraceZero_action_coordinates433 (g : GL I (Square k)) (Z : sl₂) :
    coords (nativeTraceZeroConjugation433 g Z) =
      traceZeroActualJetAction433 (res g) (squareNormalizedFirst433 g) (coords Z) := by
  let x := coords Z
  let y := traceZeroActualJetAction433 (res g) (squareNormalizedFirst433 g) x
  have hx : Z.val = jet x.1.val x.2.val := by
    have h := (coords).symm_apply_apply Z
    exact (congrArg Subtype.val h).symm
  have H := squareMatrixAdjoint_traceZeroJet433 k I g (res g) (squareNormalizedFirst433 g)
    (squareNormalizedFirst_coordinates433 g) x
  have hz : nativeTraceZeroConjugation433 g Z = (coords).symm y := by
    apply Subtype.ext
    change g.val * Z.val * g⁻¹.val = jet y.1.val y.2.val
    rw [hx]
    exact H
  rw [hz, AddEquiv.apply_symm_apply]

#print axioms squareNormalizedFirst_coordinates433
#print axioms squareNormalizedFirst_mul433
#print axioms nativeSquareTraceZero_action_coordinates433

end LiftingAudit
