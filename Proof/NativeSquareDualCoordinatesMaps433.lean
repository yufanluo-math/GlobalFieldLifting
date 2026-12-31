module

public import NativeSquareTwistedDualIso433

@[expose] public section


/-! Both coefficient maps in the dual sequence are read by the same
crossed trace pairing used in the primal short exact sequence. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433 GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option quotPrecheck false

attribute [local instance 2000] Rep.hV2

variable {k I G : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I] [Group G]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "D" => Matrix I I k ⧸ traceZeroScalarLine k I
local notation "Q" => SquareMatrixModScalars k I
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I
local notation "dcoords" => squareScalarCoordinateEquiv k I
local notation "incl" => squareTraceZeroInclusion433 k I
local notation "proj" => squareTraceZeroProjection433 k I

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

theorem nativeSquareTwistedDualMap_inclusion_eval433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) (v : Q) (x : sl) :
    (nativeSquareTwistedDualMap433 p i₀ χ r).hom v ((nativeSquareTraceZeroIncl433 r).hom x) =
      traceZeroPrimePairing433 p i₀ (dcoords v).1 x := by
  change (nativeSquareTwistedDualMap433 p i₀ χ r).hom v (incl x) = _
  rw [nativeSquareTwistedDualMap_eval433, squareTraceZeroInclusion_coordinates433,
    traceZeroPrimeCrossDual_apply433]
  change traceZeroPrimePairing433 p i₀ (dcoords v).1 x +
    traceZeroPrimePairing433 p i₀ (dcoords v).2 0 = _
  rw [map_zero, add_zero]

theorem nativeSquareTwistedDualMap_projection_eval433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I (Square k)) (u : D) (X : sl₂) :
    (nativeSquareTwistedDualMap433 p i₀ χ r).hom ((dcoords).symm (0, u)) X =
      traceZeroPrimePairing433 p i₀ u ((nativeSquareTraceZeroProj433 r).hom X) := by
  change (nativeSquareTwistedDualMap433 p i₀ χ r).hom ((dcoords).symm (0, u)) X =
    traceZeroPrimePairing433 p i₀ u (proj X)
  rw [nativeSquareTwistedDualMap_eval433, AddEquiv.apply_symm_apply, traceZeroPrimeCrossDual_apply433]
  change traceZeroPrimePairing433 p i₀ 0 (coords X).2 +
    traceZeroPrimePairing433 p i₀ u (coords X).1 = _
  rw [map_zero, LinearMap.zero_apply, zero_add]
  rfl

#print axioms nativeSquareTwistedDualMap_inclusion_eval433
#print axioms nativeSquareTwistedDualMap_projection_eval433

end LiftingAudit
