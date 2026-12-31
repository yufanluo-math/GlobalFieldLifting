module

public import TraceZeroPrimeCrossDual433
public import NativeSquareNormalizedAction433
public import TruncatedSquareTwistedTopPairing433
public import TruncatedSquareScaledLogCocycle433

@[expose] public section


/-! The crossed prime trace pairing on the literal square matrix
quotient and the original trace-zero square coefficients, including the
cyclotomic twist. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option quotPrecheck false

variable {k I G : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I] [Group G]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "D" => Matrix I I k ⧸ traceZeroScalarLine k I
local notation "Q" => SquareMatrixModScalars k I
local notation "q" => (traceZeroScalarLine k I).mkQ
local notation "jet" => matrixOfSquareCoefficients k I
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I
local notation "dcoords" => squareScalarCoordinateEquiv k I
local notation "res" => squareMatrixResidual433 k I
local notation "cross" => traceZeroPrimeCrossDual433 p

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

private theorem traceZeroPrimePairing_primeScale433 (i₀ : I) (a : P) (d : D) (x : sl) :
    traceZeroPrimePairing433 p i₀ ((algebraMap P k a) • d) x =
      a * traceZeroPrimePairing433 p i₀ d x := by
  obtain ⟨A, rfl⟩ := (traceZeroScalarLine k I).mkQ_surjective d
  rw [← map_smul q]
  change traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk ((algebraMap P k a) • A)) x =
    a * traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk A) x
  rw [traceZeroPrimePairing_mk433, traceZeroPrimePairing_mk433, Matrix.mul_smul, Matrix.trace_smul]
  exact map_smul (Algebra.trace P k) a _

private theorem traceZeroPrimeCrossDual_primeScale433 (i₀ : I) (a : P) (d : D × D) (x : sl × sl) :
    cross i₀ ((algebraMap P k a) • d) x = a * cross i₀ d x := by
  rw [traceZeroPrimeCrossDual_apply433, traceZeroPrimeCrossDual_apply433, mul_add]
  exact congrArg₂ (· + ·)
    (traceZeroPrimePairing_primeScale433 p i₀ a d.1 x.2)
    (traceZeroPrimePairing_primeScale433 p i₀ a d.2 x.1)

theorem squarePrimeCrossPairing_conj433 (i₀ : I) (g : GL I (Square k)) (v : Q) (X : sl₂) :
    cross i₀ (dcoords (squareScalarAdjointAction k I g v))
      (coords (nativeTraceZeroConjugation433 g X)) = cross i₀ (dcoords v) (coords X) := by
  obtain ⟨A, hA⟩ := (traceZeroScalarLine k I).mkQ_surjective (dcoords v).1
  obtain ⟨B, hB⟩ := (traceZeroScalarLine k I).mkQ_surjective (dcoords v).2
  have hv : v = squareMatrixModScalarsMk k I (jet A B) := by
    apply (dcoords).injective
    rw [squareScalarCoordinateEquiv_matrixOf]
    exact Prod.ext hA.symm hB.symm
  rw [hv, nativeSquareTraceZero_action_coordinates433,
    traceZeroPrimeCrossDual_apply433, traceZeroPrimeCrossDual_apply433,
    squareScalarCoordinateEquiv_matrixOf]
  exact squareScalarAdjoint_actualDualPairing k I p i₀ g (res g)
    (squareNormalizedFirst433 g) A B (coords X) (squareNormalizedFirst_coordinates433 g)

theorem squarePrimeCrossPairing_twisted433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) (g : G) (v : Q) (X : sl₂) :
    cross i₀ (dcoords (squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r g v))
      (coords (nativeTraceZeroConjugation433 (r g) X)) =
        (χ g).val * cross i₀ (dcoords v) (coords X) := by
  rw [squareTwistedAdjointAction_apply433]
  change cross i₀ (dcoords (squareMatrixModScalarsScale433 k I
    (squareConstant k (algebraMap P k (χ g).val)) (squareScalarAdjointAction k I (r g) v)))
      (coords (nativeTraceZeroConjugation433 (r g) X)) = _
  rw [squareConstantScale_coordinates433, traceZeroPrimeCrossDual_primeScale433,
    squarePrimeCrossPairing_conj433]

#print axioms squarePrimeCrossPairing_conj433
#print axioms squarePrimeCrossPairing_twisted433

end LiftingAudit
