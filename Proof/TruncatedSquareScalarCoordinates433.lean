module

public import TruncatedSquareCoefficients433
public import TruncatedMatrixScalarLog433
public import TraceZeroScalarBracketCentralizer433

@[expose] public section


/-! The actual square matrix scalar quotient has exactly the two
scalar-quotient coefficients used by the manuscript's dual jets. -/

noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix

set_option Elab.async false
set_option maxHeartbeats 1000000

variable (k I : Type*) [Field k]

local notation "Mat" => Matrix I I k
local notation "Mat₂" => Matrix I I (Square k)
local notation "Sc" => traceZeroScalarLine k I
local notation "Q" => Mat ⧸ Sc
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)

def matrixOfSquareCoefficients (A B : Mat) : Mat₂ :=
  Matrix.of fun i j => squareOfCoefficients k (A i j) (B i j)

@[simp] theorem mapSquareCoeff_zero_matrixOf (A B : Mat) :
    (squareCoeff k 0).mapMatrix (matrixOfSquareCoefficients k I A B) = A := by
  ext i j
  exact squareCoeff_ofCoefficients_zero k (A i j) (B i j)

@[simp] theorem mapSquareCoeff_one_matrixOf (A B : Mat) :
    (squareCoeff k 1).mapMatrix (matrixOfSquareCoefficients k I A B) = B := by
  ext i j
  exact squareCoeff_ofCoefficients_one k (A i j) (B i j)

theorem squareMatrixCoefficients_ext {A B : Mat₂}
    (h₀ : (squareCoeff k 0).mapMatrix A = (squareCoeff k 0).mapMatrix B)
    (h₁ : (squareCoeff k 1).mapMatrix A = (squareCoeff k 1).mapMatrix B) : A = B := by
  ext i j
  apply square_ext k
  intro n
  fin_cases n
  · exact congrArg (fun M : Mat => M i j) h₀
  · exact congrArg (fun M : Mat => M i j) h₁

variable [Fintype I] [DecidableEq I]

private theorem mapSquareCoeff_scalar (n : Fin 2) (r : Square k) :
    (squareCoeff k n).mapMatrix (Matrix.scalar I r) = squareCoeff k n r • (1 : Mat) := by
  ext i j
  change squareCoeff k n ((Matrix.scalar I r) i j) = (squareCoeff k n r • (1 : Mat)) i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs with h
  · rw [mul_one]
  · rw [map_zero, mul_zero]

private def scalarPairOnMatrices : Mat₂ →+ Q × Q :=
  let projection : Mat →+ Q := (q).toAddMonoidHom
  (projection.comp (squareCoeff k 0).mapMatrix).prod
    (projection.comp (squareCoeff k 1).mapMatrix)

def squareScalarCoordinates : SquareMatrixModScalars k I →+ Q × Q :=
  QuotientAddGroup.lift (squareMatrixScalars k I) (scalarPairOnMatrices k I) (by
    rintro _ ⟨r, rfl⟩
    change (q ((squareCoeff k 0).mapMatrix (Matrix.scalar I r)),
      q ((squareCoeff k 1).mapMatrix (Matrix.scalar I r))) = 0
    apply Prod.ext
    · change q ((squareCoeff k 0).mapMatrix (Matrix.scalar I r)) = 0
      rw [mapSquareCoeff_scalar]
      exact (Submodule.Quotient.mk_eq_zero Sc).mpr
        (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    · change q ((squareCoeff k 1).mapMatrix (Matrix.scalar I r)) = 0
      rw [mapSquareCoeff_scalar]
      exact (Submodule.Quotient.mk_eq_zero Sc).mpr
        (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))

@[simp] theorem squareScalarCoordinates_mk (A : Mat₂) :
    squareScalarCoordinates k I (squareMatrixModScalarsMk k I A) =
      (q ((squareCoeff k 0).mapMatrix A), q ((squareCoeff k 1).mapMatrix A)) := rfl

theorem squareScalarCoordinates_bijective : Function.Bijective (squareScalarCoordinates k I) := by
  constructor
  · apply (injective_iff_map_eq_zero (squareScalarCoordinates k I)).mpr
    intro x hx
    obtain ⟨A, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k I) x
    change squareScalarCoordinates k I (squareMatrixModScalarsMk k I A) = 0 at hx
    rw [squareScalarCoordinates_mk] at hx
    have h₀ : q ((squareCoeff k 0).mapMatrix A) = 0 := congrArg Prod.fst hx
    have h₁ : q ((squareCoeff k 1).mapMatrix A) = 0 := congrArg Prod.snd hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero Sc).mp h₀)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero Sc).mp h₁)
    have hA : Matrix.scalar I (squareOfCoefficients k a b) = A := by
      apply squareMatrixCoefficients_ext k I
      · rw [mapSquareCoeff_scalar, squareCoeff_ofCoefficients_zero, ha]
      · rw [mapSquareCoeff_scalar, squareCoeff_ofCoefficients_one, hb]
    apply (QuotientAddGroup.eq_zero_iff A).mpr
    exact ⟨squareOfCoefficients k a b, hA⟩
  · rintro ⟨u, v⟩
    obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective Sc u
    obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective Sc v
    refine ⟨squareMatrixModScalarsMk k I (matrixOfSquareCoefficients k I A B), ?_⟩
    rw [squareScalarCoordinates_mk, mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf]
    rfl

def squareScalarCoordinateEquiv : SquareMatrixModScalars k I ≃+ Q × Q :=
  AddEquiv.ofBijective (squareScalarCoordinates k I) (squareScalarCoordinates_bijective k I)

theorem squareScalarCoordinateEquiv_matrixOf (A B : Mat) :
    squareScalarCoordinateEquiv k I
      (squareMatrixModScalarsMk k I (matrixOfSquareCoefficients k I A B)) = (q A, q B) := by
  change squareScalarCoordinates k I
    (squareMatrixModScalarsMk k I (matrixOfSquareCoefficients k I A B)) = _
  rw [squareScalarCoordinates_mk, mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf]

#print axioms squareScalarCoordinates_bijective
#print axioms squareScalarCoordinateEquiv_matrixOf

end TruncatedPolynomialCube433
