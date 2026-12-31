module

public import NativeSquareTraceZeroSequence433

@[expose] public section


/-! The original adjoint coefficients of the square sequence are finite
and killed by the residue prime, as needed for the Cartier comparisons. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433

set_option Elab.async false
set_option maxHeartbeats 900000

variable {k I G : Type} [Field k] [Fintype I] [DecidableEq I] [Group G]

local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "coords" => squareTraceZeroCoordinateEquiv433 k I

variable (r : G →* GL I (Square k))

theorem nativeSquareResidualRep_finite433 [Finite k] :
    Finite (nativeSquareResidualRep433 r) :=
  inferInstanceAs (Finite sl)

theorem nativeSquareTraceZeroRep_finite433 [Finite k] :
    Finite (nativeSquareTraceZeroRep433 r) :=
  Finite.of_injective (coords) (coords).injective

variable (p : ℕ) [CharP k p]

theorem nativeSquareResidualRep_nsmul_eq_zero433 (x : nativeSquareResidualRep433 r) :
    p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]

theorem nativeSquareTraceZeroRep_nsmul_eq_zero433 (x : nativeSquareTraceZeroRep433 r) :
    p • x = 0 := by
  apply (coords).injective
  rw [map_nsmul, map_zero]
  exact Prod.ext (nativeSquareResidualRep_nsmul_eq_zero433 r p (coords x).1)
    (nativeSquareResidualRep_nsmul_eq_zero433 r p (coords x).2)

#print axioms nativeSquareResidualRep_finite433
#print axioms nativeSquareTraceZeroRep_finite433
#print axioms nativeSquareTraceZeroRep_nsmul_eq_zero433

end LiftingAudit
