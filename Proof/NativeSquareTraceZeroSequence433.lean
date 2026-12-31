module

public import NativeSquareNormalizedAction433
public import GroundTheory.ProfiniteCohomology.LocalTateDuality.Bockstein

@[expose] public section


/-! The exact trace-zero adjoint sequence on the original square
matrices, as a sequence of native Galois coefficient representations. -/

noncomputable section

namespace LiftingAudit

open Matrix CategoryTheory TruncatedPolynomialCube433 GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxSynthPendingDepth 1
set_option quotPrecheck false

variable {k I G : Type} [Field k] [Fintype I] [DecidableEq I] [Group G]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I
local notation "incl" => squareTraceZeroInclusion433 k I
local notation "proj" => squareTraceZeroProjection433 k I
local notation "res" => squareMatrixResidual433 k I

attribute [local instance 2000] Rep.hV2

abbrev nativeSquareResidualRep433 (r : G →* GL I (Square k)) : Rep.{0} (ULift.{0} ℤ) G :=
  nativeTraceZeroAdjointRep433 ((res).comp r)

abbrev nativeSquareTraceZeroRep433 (r : G →* GL I (Square k)) : Rep.{0} (ULift.{0} ℤ) G :=
  nativeTraceZeroAdjointRep433 r

theorem nativeSquareResidualRep_action433 (r : G →* GL I (Square k)) (g : G) (x : sl) :
    (nativeSquareResidualRep433 r).ρ g x = traceZeroAdjoint433 (res (r g)) x := rfl

theorem nativeSquareTraceZeroRep_action433 (r : G →* GL I (Square k)) (g : G) (x : sl₂) :
    coords ((nativeSquareTraceZeroRep433 r).ρ g x) =
      traceZeroActualJetAction433 (res (r g)) (squareNormalizedFirst433 (r g)) (coords x) :=
  nativeSquareTraceZero_action_coordinates433 (r g) x

private theorem squareTraceZeroBracket_zero433 (c : Mat) :
    traceZeroMatrixBracketLeft433 c (0 : sl) = 0 := by
  apply Subtype.ext
  change c * (0 : Mat) - 0 * c = 0
  rw [mul_zero, zero_mul, sub_zero]

private theorem squareTraceZeroAdjoint_zero433 (s : GL I k) :
    traceZeroAdjoint433 s (0 : sl) = 0 := by
  exact map_zero (nativeTraceZeroConjugation433 s)

def nativeSquareTraceZeroIncl433 (r : G →* GL I (Square k)) :
    nativeSquareResidualRep433 r ⟶ nativeSquareTraceZeroRep433 r :=
  Rep.ofHom ⟨uliftIntLinearMap.{0} incl, fun g => by
    apply LinearMap.ext
    intro x
    change incl ((nativeSquareResidualRep433 r).ρ g x) =
      (nativeSquareTraceZeroRep433 r).ρ g (incl x)
    apply (coords).injective
    rw [squareTraceZeroInclusion_coordinates433, nativeSquareTraceZeroRep_action433,
      squareTraceZeroInclusion_coordinates433, nativeSquareResidualRep_action433]
    simp only [traceZeroActualJetAction433, traceZeroFullJetShear433,
      squareTraceZeroAdjoint_zero433, squareTraceZeroBracket_zero433, add_zero]⟩

def nativeSquareTraceZeroProj433 (r : G →* GL I (Square k)) :
    nativeSquareTraceZeroRep433 r ⟶ nativeSquareResidualRep433 r :=
  Rep.ofHom ⟨uliftIntLinearMap.{0} proj, fun g => by
    apply LinearMap.ext
    intro x
    change (coords ((nativeSquareTraceZeroRep433 r).ρ g x)).1 =
      (nativeSquareResidualRep433 r).ρ g (proj x)
    rw [nativeSquareTraceZeroRep_action433, traceZeroActualJetAction_fst433,
      nativeSquareResidualRep_action433]
    rfl⟩

def nativeSquareTraceZeroSequence433 (r : G →* GL I (Square k)) :
    ShortComplex (Rep.{0} (ULift.{0} ℤ) G) :=
  ShortComplex.mk (nativeSquareTraceZeroIncl433 r) (nativeSquareTraceZeroProj433 r) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change (coords (incl x)).1 = 0
    rw [squareTraceZeroInclusion_coordinates433])

theorem nativeSquareTraceZeroSequence_shortExact433 (r : G →* GL I (Square k)) :
    (nativeSquareTraceZeroSequence433 r).ShortExact where
  exact := by
    refine shortComplex_exact_of_forall_exists (nativeSquareTraceZeroSequence433 r) ?_
    intro y hy
    change proj y = 0 at hy
    exact ((squareTraceZeroShortExact433 k I).2.1 y).mp hy
  mono_f := (Rep.mono_iff_injective _).mpr (squareTraceZeroShortExact433 k I).1
  epi_g := (Rep.epi_iff_surjective _).mpr (squareTraceZeroShortExact433 k I).2.2

variable [TopologicalSpace G]

theorem nativeSquareResidualRep_isDiscrete433 (r : G →* GL I (Square k)) (hr : IsLocallyConstant r) :
    IsDiscreteRep (nativeSquareResidualRep433 r) :=
  nativeTraceZeroAdjointRep_isDiscrete433 ((res).comp r) (hr.comp res)

theorem nativeSquareTraceZeroRep_isDiscrete433 (r : G →* GL I (Square k)) (hr : IsLocallyConstant r) :
    IsDiscreteRep (nativeSquareTraceZeroRep433 r) :=
  nativeTraceZeroAdjointRep_isDiscrete433 r hr

#print axioms nativeSquareTraceZeroRep_action433
#print axioms nativeSquareTraceZeroSequence_shortExact433
#print axioms nativeSquareResidualRep_isDiscrete433
#print axioms nativeSquareTraceZeroRep_isDiscrete433

end LiftingAudit
