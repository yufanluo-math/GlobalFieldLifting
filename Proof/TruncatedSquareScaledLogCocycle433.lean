module

public import TruncatedSquareTwistedAdjoint433
public import TruncatedSquareScalarLogCoordinates433
public import TruncatedCubicMatrixJets433

@[expose] public section


/-! The actual scalar log term is a cocycle for the original twisted
square action when the twist is trivial or its coefficient is zero. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Matrix LiftingAudit

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable (k I : Type*) [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Q" => SquareMatrixModScalars k I
local notation "jet" => matrixOfSquareCoefficients k I
local notation "coords" => squareScalarCoordinateEquiv k I
local notation "q" => (traceZeroScalarLine k I).mkQ
local notation "scale" => squareMatrixModScalarsScale433 k I
local notation "sC" => squareConstant k

theorem squareConstantScale_coordinates433 (a : k) (v : Q) :
    coords (scale (sC a) v) = a • coords v := by
  obtain ⟨M, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k I) v
  let A := (squareCoeff k 0).mapMatrix M
  let B := (squareCoeff k 1).mapMatrix M
  have hM : jet A B = M := by
    apply squareMatrixCoefficients_ext k I
    · exact mapSquareCoeff_zero_matrixOf k I A B
    · exact mapSquareCoeff_one_matrixOf k I A B
  have hScale : sC a • jet A B = jet (a • A) (a • B) := by
    ext i j
    change (sC a) * squareOfCoefficients k (A i j) (B i j) =
      squareOfCoefficients k (a * A i j) (a * B i j)
    apply square_ext k
    intro n
    have h₀ : squareCoeff k 0 (sC a) = a := by
      change (Polynomial.C a).coeff 0 = a
      simp only [Polynomial.coeff_C_zero]
    have h₁ : squareCoeff k 1 (sC a) = 0 := by
      change (Polynomial.C a).coeff 1 = 0
      simp only [Polynomial.coeff_C, one_ne_zero, if_false]
    fin_cases n
    · change squareCoeff k 0 _ = squareCoeff k 0 _
      rw [squareCoeff_zero_mul, h₀, squareCoeff_ofCoefficients_zero,
        squareCoeff_ofCoefficients_zero]
    · change squareCoeff k 1 _ = squareCoeff k 1 _
      rw [squareCoeff_one_mul, h₀, h₁, squareCoeff_ofCoefficients_zero,
        squareCoeff_ofCoefficients_one, zero_mul, add_zero, squareCoeff_ofCoefficients_one]
  change coords (scale (sC a) (squareMatrixModScalarsMk k I M)) =
    a • coords (squareMatrixModScalarsMk k I M)
  rw [← hM, squareMatrixModScalarsScale_mk433, hScale,
    squareScalarCoordinateEquiv_matrixOf, squareScalarCoordinateEquiv_matrixOf]
  simp only [Prod.smul_mk, map_smul]

variable {G : Type*} [Group G]

def squareScaledLog433 (A : GL I (Ring k)) (a : k) : Q :=
  scale (sC a) (scalarMatrixLogDerivativeSquare k I A)

theorem squareScaledLog_normalizedCoordinates433 (A : GL I (Ring k)) (a : k) (X Y : Mat)
    (hA : A.val = matrixOfCubicCoefficients433 k I 1 X Y) :
    coords (squareScaledLog433 k I A a) = (q (a • X), q (a • ((2 : k) • Y - X ^ 2))) := by
  unfold squareScaledLog433
  rw [squareConstantScale_coordinates433, scalarMatrixLogDerivativeSquare_normalizedCoordinates k I A X Y
    (fun i j => congrArg (fun M : Matrix I I (Ring k) => M i j) hA)]
  simp only [Prod.smul_mk, map_smul]

theorem squareScaledLog_cocycle433 (ρ : G →* GL I (Ring k))
    (χ : G →* kˣ) (a : k) (hCompat : a = 0 ∨ χ = 1) (g h : G) :
    let action := squareTwistedAdjointAction433 k I χ ((linearGroupReduceSquare k I).comp ρ)
    squareScaledLog433 k I (ρ (g * h)) a = squareScaledLog433 k I (ρ g) a +
      action g (squareScaledLog433 k I (ρ h) a) := by
  dsimp only
  rcases hCompat with rfl | rfl
  · have hZero (A : GL I (Ring k)) : squareScaledLog433 k I A 0 = 0 := by
      apply (coords).injective
      rw [squareScaledLog433, squareConstantScale_coordinates433, zero_smul, map_zero]
    rw [hZero, hZero, hZero, map_zero, add_zero]
  · unfold squareScaledLog433
    rw [scalarMatrixLogDerivativeSquare_comp_cocycle, map_add, squareTwistedAdjointAction_apply433]
    change _ = _ + scale (sC 1) (squareScalarAdjointAction k I (linearGroupReduceSquare k I (ρ g))
      (scale (sC a) (scalarMatrixLogDerivativeSquare k I (ρ h))))
    rw [map_one, squareMatrixModScalarsScale_one433, squareMatrixModScalarsScale_commutes_adjoint433]

#print axioms squareConstantScale_coordinates433
#print axioms squareScaledLog_normalizedCoordinates433
#print axioms squareScaledLog_cocycle433

end TruncatedPolynomialCube433
