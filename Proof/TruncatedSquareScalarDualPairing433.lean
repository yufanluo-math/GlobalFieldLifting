module

public import TruncatedSquareScalarAdjointCoordinates433
public import TraceZeroPrimePairing433
public import TraceZeroJetCrossTwist433
public import Mathlib.Tactic.Abel

@[expose] public section


/-! The scalar-quotient square adjoint is the actual dual of the jet
action for the crossed field-trace pairing at trivial cyclotomic twist. -/

noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix

set_option Elab.async false
set_option maxHeartbeats 1200000

variable (k I : Type*) [Field k] [Fintype k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "Tr" => Algebra.trace P k
local notation "jet" => matrixOfSquareCoefficients k I
local notation "conj" => traceZeroMatrixConj433

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

omit [Fintype k] [DecidableEq I] [Fact (Nat.Prime p)] [CharP k p] in
private theorem trace_cross_brackets_cancel (c A X : Mat) :
    (X * (c * A - A * c) + (c * X - X * c) * A).trace = 0 := by
  have h : X * (c * A - A * c) + (c * X - X * c) * A =
      c * (X * A) - (X * A) * c := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [h, Matrix.trace_sub, Matrix.trace_mul_comm c, sub_self]

theorem squareScalarAdjoint_actualDualPairing (i₀ : I) (g : GL I (Square k)) (s : GL I k)
    (c A B : Mat) (x : sl × sl) (hg : g.val = jet s.val (c * s.val)) :
    let d := squareScalarCoordinateEquiv k I
      (squareScalarAdjointAction k I g (squareMatrixModScalarsMk k I (jet A B)))
    let y := traceZeroActualJetAction433 s c x
    traceZeroPrimePairing433 p i₀ d.1 y.2 + traceZeroPrimePairing433 p i₀ d.2 y.1 =
      traceZeroPrimePairing433 p i₀ (q A) x.2 + traceZeroPrimePairing433 p i₀ (q B) x.1 := by
  dsimp only
  rw [squareScalarAdjoint_originalJet k I g s c A B hg]
  have hPair (Z : Mat) (W : sl) :
      traceZeroPrimePairing433 p i₀ (q Z) W = Tr ((W.val * Z).trace) :=
    traceZeroPrimePairing_mk433 p i₀ Z W
  simp only [hPair]
  let S := conj s x.1.val
  let T := conj s x.2.val
  let U := conj s A
  let V := conj s B
  change Tr (((T + (c * S - S * c)) * U).trace) + Tr ((S * (V + (c * U - U * c))).trace) =
    Tr ((x.2.val * A).trace) + Tr ((x.1.val * B).trace)
  rw [← map_add, ← map_add, ← Matrix.trace_add, ← Matrix.trace_add]
  apply congrArg Tr
  have h : (T + (c * S - S * c)) * U + S * (V + (c * U - U * c)) =
      (T * U + S * V) + (S * (c * U - U * c) + (c * S - S * c) * U) := by
    rw [add_mul, mul_add]
    abel
  rw [h, Matrix.trace_add, trace_cross_brackets_cancel, add_zero]
  change (conj s x.2.val * conj s A + conj s x.1.val * conj s B).trace =
    (x.2.val * A + x.1.val * B).trace
  simp only [Matrix.trace_add]
  exact congrArg₂ (· + ·)
    ((congrArg Matrix.trace (traceZeroMatrixConj_mul433 s x.2.val A)).trans
      (traceZeroMatrixConj_trace433 s (x.2.val * A)))
    ((congrArg Matrix.trace (traceZeroMatrixConj_mul433 s x.1.val B)).trans
      (traceZeroMatrixConj_trace433 s (x.1.val * B)))

#print axioms squareScalarAdjoint_actualDualPairing

end TruncatedPolynomialCube433
