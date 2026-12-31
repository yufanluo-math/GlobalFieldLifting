module

public import GroundTheory.ProfiniteCohomology.GaloisCohomology.UnitsInflationCochainsFHomApply
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section


/-! Native continuous-cohomology coefficients on literal traceless
matrices, with the action of the given matrix representation. -/

noncomputable section

namespace LiftingAudit

open Matrix CategoryTheory GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 1100000

variable {G R I : Type} [CommRing R] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I R
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I R R)

def nativeTraceZeroConjugation433 (g : GL I R) : sl →+ sl where
  toFun X := ⟨g.val * X.val * g⁻¹.val, by
    change (g.val * X.val * g⁻¹.val).trace = 0
    rw [Matrix.trace_mul_cycle g.val X.val g⁻¹.val,
      show g⁻¹.val * g.val = 1 from g.inv_val, one_mul]
    exact X.property⟩
  map_zero' := by
    apply Subtype.ext
    change g.val * (0 : Mat) * g⁻¹.val = 0
    rw [mul_zero, zero_mul]
  map_add' X Y := by
    apply Subtype.ext
    change g.val * (X.val + Y.val) * g⁻¹.val =
      g.val * X.val * g⁻¹.val + g.val * Y.val * g⁻¹.val
    rw [mul_add, add_mul]

theorem nativeTraceZeroConjugation_val433 (g : GL I R) (X : sl) :
    (nativeTraceZeroConjugation433 g X).val = g.val * X.val * g⁻¹.val := rfl

def nativeTraceZeroRepresentation433 : Representation (ULift.{0} ℤ) (GL I R) sl where
  toFun g := uliftIntLinearMap.{0} (nativeTraceZeroConjugation433 g)
  map_one' := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (1 : Mat) * X.val * 1 = X.val
    rw [one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change ((g * h).val * X.val) * (g * h)⁻¹.val =
      g.val * (h.val * X.val * h⁻¹.val) * g⁻¹.val
    rw [_root_.mul_inv_rev]
    change (g.val * h.val) * X.val * (h⁻¹.val * g⁻¹.val) =
      g.val * (h.val * X.val * h⁻¹.val) * g⁻¹.val
    simp only [mul_assoc]

variable [Group G]

abbrev nativeTraceZeroAdjointRep433 (r : G →* GL I R) : Rep.{0} (ULift.{0} ℤ) G :=
  Rep.of (nativeTraceZeroRepresentation433.comp r)

theorem nativeTraceZeroAdjointRep_action433 (r : G →* GL I R) (g : G) (x : sl) :
    (nativeTraceZeroAdjointRep433 r).ρ g x = nativeTraceZeroConjugation433 (r g) x := rfl

variable [TopologicalSpace G]

theorem nativeTraceZeroAdjointRep_isDiscrete433 (r : G →* GL I R) (hr : IsLocallyConstant r) :
    IsDiscreteRep (nativeTraceZeroAdjointRep433 r) := by
  constructor
  intro X
  change IsOpen (r ⁻¹' {g : GL I R | nativeTraceZeroConjugation433 g X = X})
  exact hr _

#print axioms nativeTraceZeroAdjointRep_action433
#print axioms nativeTraceZeroAdjointRep_isDiscrete433

end LiftingAudit
