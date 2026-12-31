module

public import NativeSquareCoefficientsFinite433
public import NativeSquareTwistedDualIso433

@[expose] public section


/-! Continuity of the two finite dual coefficients in the original
trace-zero square sequence. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh Matrix TruncatedPolynomialCube433

attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 800000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {k I : Type} [Field k] [Finite k] [Fintype I] [DecidableEq I]

theorem nativeSquareTraceZeroDual_isDiscrete433 (T : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep T]
    (r : G →* GL I (Square k)) (hr : IsLocallyConstant r) :
    IsDiscreteRep (dualRep T (nativeSquareTraceZeroRep433 r)) := by
  let : IsDiscreteRep (nativeSquareTraceZeroRep433 r) := nativeSquareTraceZeroRep_isDiscrete433 r hr
  let : Finite (nativeSquareTraceZeroRep433 r) := nativeSquareTraceZeroRep_finite433 r
  exact isDiscreteRep_dualRep T (nativeSquareTraceZeroRep433 r)

theorem nativeSquareResidualDual_isDiscrete433 (T : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep T]
    (r : G →* GL I (Square k)) (hr : IsLocallyConstant r) :
    IsDiscreteRep (dualRep T (nativeSquareResidualRep433 r)) := by
  let : IsDiscreteRep (nativeSquareResidualRep433 r) := nativeSquareResidualRep_isDiscrete433 r hr
  let : Finite (nativeSquareResidualRep433 r) := nativeSquareResidualRep_finite433 r
  exact isDiscreteRep_dualRep T (nativeSquareResidualRep433 r)

omit [IsTopologicalGroup G] in
theorem nativePrimeTwistRep_isDiscrete433 (p : ℕ) [Fact p.Prime]
    (χ : G →* (ZMod p)ˣ) (hχ : IsLocallyConstant χ) :
    IsDiscreteRep (nativePrimeTwistRep433 p χ) :=
  nativeAdditiveActionRep_isDiscrete433 (nativePrimeUnitAction433 p χ)
    (fun v => hχ.comp (fun u : (ZMod p)ˣ => u.val * v))

#print axioms nativeSquareTraceZeroDual_isDiscrete433
#print axioms nativeSquareResidualDual_isDiscrete433
#print axioms nativePrimeTwistRep_isDiscrete433

end LiftingAudit
