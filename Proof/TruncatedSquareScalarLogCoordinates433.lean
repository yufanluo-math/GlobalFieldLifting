module

public import TruncatedSquareScalarCoordinates433
public import TruncatedMatrixLogDerivativeNormalized433

@[expose] public section


/-! The literal normalized matrix logarithmic derivative in the
manuscript's two scalar-quotient coordinates. -/

noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix Polynomial

set_option Elab.async false

variable (k I : Type*) [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)

theorem scalarMatrixLogDerivativeSquare_normalizedCoordinates
    (A : GL I (Ring k)) (X Y : Mat)
    (hA : ∀ i j, A.val i j = ofCoefficients k ((1 : Mat) i j) (X i j) (Y i j)) :
    squareScalarCoordinateEquiv k I (scalarMatrixLogDerivativeSquare k I A) =
      (q X, q ((2 : k) • Y - X ^ 2)) := by
  unfold scalarMatrixLogDerivativeSquare
  rw [matrixLogDerivativeSquare_normalized k I A X Y hA]
  have hMatrix (U V : Mat) :
      (squareConstant k).mapMatrix U + mkSquare k Polynomial.X • (squareConstant k).mapMatrix V =
        matrixOfSquareCoefficients k I U V := by
    ext i j
    change mkSquare k (C (U i j)) + mkSquare k Polynomial.X * mkSquare k (C (V i j)) =
      mkSquare k (C (U i j) + C (V i j) * Polynomial.X)
    rw [map_add, map_mul, mul_comm (mkSquare k Polynomial.X)]
  rw [hMatrix, squareScalarCoordinateEquiv_matrixOf]

theorem scalarMatrixLogDerivativeSquare_normalizedCoordinates_charTwo [CharP k 2]
    (A : GL I (Ring k)) (X Y : Mat)
    (hA : ∀ i j, A.val i j = ofCoefficients k ((1 : Mat) i j) (X i j) (Y i j)) :
    squareScalarCoordinateEquiv k I (scalarMatrixLogDerivativeSquare k I A) = (q X, q (X ^ 2)) := by
  rw [scalarMatrixLogDerivativeSquare_normalizedCoordinates k I A X Y hA]
  have hTwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hNeg (Z : Mat) : -Z = Z := by
    ext i j
    change -Z i j = Z i j
    apply (neg_eq_iff_add_eq_zero).mpr
    rw [← two_mul, hTwo, zero_mul]
  rw [hTwo, zero_smul, zero_sub, hNeg]

#print axioms scalarMatrixLogDerivativeSquare_normalizedCoordinates
#print axioms scalarMatrixLogDerivativeSquare_normalizedCoordinates_charTwo

end TruncatedPolynomialCube433
