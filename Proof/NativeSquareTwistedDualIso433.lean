module

public import NativeSquarePrimeCrossDual433
public import NativeSquareCrossPairing433
public import NativeSquareTraceZeroSequence433
public import GroundTheory.ProfiniteCohomology.PoitouTate.BrauerInvZOfIsSepClosureCohomologyULiftIntAddEqu

@[expose] public section


/-! Equivariant realization of the dual of the literal square
trace-zero representation in the prime-field cyclotomic coordinate. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory Matrix TruncatedPolynomialCube433 GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxSynthPendingDepth 1
set_option quotPrecheck false

attribute [local instance 2000] Rep.hV2

variable {k I G : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I] [Group G]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Q" => SquareMatrixModScalars k I
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))

def nativePrimeUnitAction433 (χ : G →* Pˣ) : G →* AddMonoid.End P where
  toFun g :=
    { toFun := fun x => (χ g).val * x
      map_zero' := mul_zero _
      map_add' := mul_add _ }
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    change (χ 1).val * x = x
    rw [map_one, Units.val_one, one_mul]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    change (χ (g * h)).val * x = (χ g).val * ((χ h).val * x)
    rw [map_mul, Units.val_mul, mul_assoc]

abbrev nativePrimeTwistRep433 (χ : G →* Pˣ) : Rep.{0} (ULift.{0} ℤ) G :=
  nativeAdditiveActionRep433 (nativePrimeUnitAction433 p χ)

abbrev nativeSquareTwistedAdjointRep433 (χ : G →* Pˣ) (r : G →* GL I (Square k)) :
    Rep.{0} (ULift.{0} ℤ) G :=
  nativeAdditiveActionRep433 (squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r)

omit [Fintype k] in
theorem nativeSquareTwistedAdjointRep_action433
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) (g : G) (v : Q) :
    (nativeSquareTwistedAdjointRep433 p χ r).ρ g v =
      squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r g v := rfl

omit [Fintype k] in
private theorem nativeTraceZeroSquareConjugation_inverse433
    (r : G →* GL I (Square k)) (g : G) (x : sl₂) :
    nativeTraceZeroConjugation433 (r g) (nativeTraceZeroConjugation433 (r g⁻¹) x) = x := by
  let ρ := (nativeSquareTraceZeroRep433 r).ρ
  have h : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun a : Module.End (ULift.{0} ℤ) sl₂ => a x) h

def nativeSquareTwistedDualMap433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) :
    nativeSquareTwistedAdjointRep433 p χ r ⟶
      dualRep (nativePrimeTwistRep433 p χ) (nativeSquareTraceZeroRep433 r) :=
  Rep.ofHom ⟨uliftIntLinearMap.{0} (nativeSquarePrimeCrossDual433 p i₀), fun g => by
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    change nativeSquarePrimeCrossDual433 p i₀
      (squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r g v) x =
        (χ g).val * nativeSquarePrimeCrossDual433 p i₀ v
          (nativeTraceZeroConjugation433 (r g⁻¹) x)
    rw [nativeSquarePrimeCrossDual_apply433, nativeSquarePrimeCrossDual_apply433]
    have h := squarePrimeCrossPairing_twisted433 p i₀ χ r g v
      (nativeTraceZeroConjugation433 (r g⁻¹) x)
    rwa [nativeTraceZeroSquareConjugation_inverse433] at h⟩

def nativeSquareTwistedDualIso433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) :
    nativeSquareTwistedAdjointRep433 p χ r ≅
      dualRep (nativePrimeTwistRep433 p χ) (nativeSquareTraceZeroRep433 r) :=
  Rep.isoOfBijective (nativeSquareTwistedDualMap433 p i₀ χ r)
    (nativeSquarePrimeCrossDual_bijective433 p i₀)

theorem nativeSquareTwistedDualMap_eval433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) (v : Q) (x : sl₂) :
    (nativeSquareTwistedDualMap433 p i₀ χ r).hom v x =
      traceZeroPrimeCrossDual433 p i₀ (squareScalarCoordinateEquiv k I v)
        (squareTraceZeroCoordinateEquiv433 k I x) := rfl

#print axioms nativeSquareTwistedAdjointRep_action433
#print axioms nativeSquareTwistedDualIso433
#print axioms nativeSquareTwistedDualMap_eval433

end LiftingAudit
