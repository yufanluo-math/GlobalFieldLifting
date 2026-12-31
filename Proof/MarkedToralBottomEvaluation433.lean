module

public import NativeSquareDualCoordinatesMaps433
public import NativeSquareDualContinuity433
public import FixedVectorDualEval433
public import MarkedFixedFrobeniusCupPrime433

@[expose] public section


/-! Evaluation of the actual two-layer dual at the marked local bottom
unramified class is the prime-field trace of its first matrix coefficient. -/
noncomputable section
namespace LiftingAudit
open CategoryTheory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel Matrix TruncatedPolynomialCube433
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1350000
set_option hygiene false

variable {G : Type} [Group G] (n : ℕ+) [Fact (n : ℕ).Prime]
local notation "P" => ZMod n
local notation "S" => zmodRep.{0} G n
local notation "T" => nativePrimeTwistRep433 n (1 : G →* Pˣ)

def markedToralSplitScalar433 : T ⟶ S :=
  Rep.ofHom ⟨uliftIntLinearMap.{0} (AddEquiv.ulift.symm : P ≃+ ULift.{0} P).toAddMonoidHom, fun g => by
    apply LinearMap.ext
    intro x
    change ULift.up ((1 : P)*x) = ULift.up x
    rw [one_mul]⟩

variable {k I : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I]
  [CharP k n] (i : I) (r : G →* GL I (Square k))
local notation "E" => nativeSquareTraceZeroRep433 r
local notation "D" => nativeSquareTwistedAdjointRep433 n (1 : G →* Pˣ) r
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "incl" => nativeSquareTraceZeroIncl433 r
local notation "bottom" C:arg => (incl).hom C
local notation "top" x:arg => (squareScalarCoordinateEquiv k I x).1
local instance : NeZero (n : ℕ) := ⟨(Fact.out : (n : ℕ).Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

def markedToralDualFunctional433 : D ⟶ dualRep (S) (E) :=
  nativeSquareTwistedDualMap433 n i 1 r ≫ (Rep.ihom (E)).map (markedToralSplitScalar433 n)

theorem markedToralDualFunctional_bottom433 (v : D) (C : sl) :
    (((markedToralDualFunctional433 n i r).hom v) (bottom C)).down =
      traceZeroPrimePairing433 n i (top v) C :=
  nativeSquareTwistedDualMap_inclusion_eval433 n i 1 r v C

omit [Fintype k] in
theorem markedToralBottom_fixed433 (hs : ∀ g : G, squareMatrixResidual433 k I (r g) = 1)
    (C : sl) (g : G) : (E).ρ g (bottom C) = bottom C := by
  rw [← Rep.hom_comm_apply, nativeSquareResidualRep_action433, hs]
  congr 1
  apply Subtype.ext
  change ((1 : GL I k).val * C.val * (1 : GL I k)⁻¹.val) = C.val
  simp

omit [Fintype k] [Fact (n : ℕ).Prime] in
theorem markedToralBottom_primeTorsion433 (C : sl) : (n : ℕ) • bottom C = 0 := by
  rw [← map_nsmul, ← map_zero (incl).hom]
  apply congrArg (incl).hom
  apply Subtype.ext
  change (n : ℕ) • C.val = 0
  ext a b
  change (n : ℕ) • C.val a b = 0
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

#print axioms markedToralSplitScalar433
#print axioms markedToralDualFunctional_bottom433
#print axioms markedToralBottom_fixed433
#print axioms markedToralBottom_primeTorsion433
end LiftingAudit
