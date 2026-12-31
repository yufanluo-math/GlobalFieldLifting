module

public import TraceZeroPrimeCrossDual433
public import TruncatedSquareTraceZeroExact433
public import NativeAdditiveActionRep433

@[expose] public section


/-! The field-trace pairing identifies the literal square scalar
quotient with the integral-linear maps from the actual square trace-zero
coefficients to the prime-field root coordinate. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433 GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {k I : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "Q" => SquareMatrixModScalars k I
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I
local notation "dcoords" => squareScalarCoordinateEquiv k I
local notation "cross" => traceZeroPrimeCrossDual433 p

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

def nativeSquarePrimeCrossDual433 (i₀ : I) : Q →+ (sl₂ →ₗ[ULift.{0} ℤ] P) where
  toFun v := uliftIntLinearMap.{0} ((cross i₀ (dcoords v)).toAddMonoidHom.comp
    (coords).toAddMonoidHom)
  map_zero' := by
    apply LinearMap.ext
    intro x
    change cross i₀ (dcoords 0) (coords x) = 0
    rw [map_zero, map_zero, LinearMap.zero_apply]
  map_add' v w := by
    apply LinearMap.ext
    intro x
    change cross i₀ (dcoords (v + w)) (coords x) =
      cross i₀ (dcoords v) (coords x) + cross i₀ (dcoords w) (coords x)
    rw [map_add, map_add, LinearMap.add_apply]

theorem nativeSquarePrimeCrossDual_apply433 (i₀ : I) (v : Q) (x : sl₂) :
    nativeSquarePrimeCrossDual433 p i₀ v x = cross i₀ (dcoords v) (coords x) := rfl

theorem nativeSquarePrimeCrossDual_bijective433 (i₀ : I) :
    Function.Bijective (nativeSquarePrimeCrossDual433 (k := k) p i₀) := by
  constructor
  · intro v w hv
    apply (dcoords).injective
    apply (cross i₀).injective
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hv ((coords).symm x)
    rw [nativeSquarePrimeCrossDual_apply433, nativeSquarePrimeCrossDual_apply433,
      AddEquiv.apply_symm_apply] at hx
    exact hx
  · intro f
    let L : (sl × sl) →ₗ[P] P :=
      (f.toAddMonoidHom.comp (coords).symm.toAddMonoidHom).toZModLinearMap p
    let v : Q := (dcoords).symm ((cross i₀).symm L)
    refine ⟨v, LinearMap.ext fun x => ?_⟩
    rw [nativeSquarePrimeCrossDual_apply433]
    change cross i₀ (dcoords ((dcoords).symm ((cross i₀).symm L))) (coords x) = f x
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    change f ((coords).symm (coords x)) = f x
    rw [AddEquiv.symm_apply_apply]

#print axioms nativeSquarePrimeCrossDual_apply433
#print axioms nativeSquarePrimeCrossDual_bijective433

end LiftingAudit
