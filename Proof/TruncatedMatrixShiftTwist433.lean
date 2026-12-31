module

public import TruncatedMatrixShift433
public import TruncatedMatrixScalarLog433

@[expose] public section


/-! Scalar twisting and the divided adjoint cocycle in the actual
truncated polynomial rings. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1400000
set_option quotPrecheck false

variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat" S:max => Matrix ι ι S
local notation "Q" => SquareMatrixModScalars R ι
local notation "c₀" => (constantCoeff R).mapMatrix
local notation "red" => (reduceSquare R).mapMatrix
local notation "cubeC" => (mk R).comp Polynomial.C
local notation "sqC" => squareConstant R
local notation "shift" => matrixShiftDown433 R ι
local notation "mkQ" => squareMatrixModScalarsMk R ι

theorem shiftDown_mul_cubeConstant433 (a : R) (x : Ring R) :
    shiftDown R (cubeC a * x) = sqC a * shiftDown R x := by
  have h₀ : coeff R 0 (cubeC a) = a := by simp [RingHom.comp_apply]
  have h₁ : coeff R 1 (cubeC a) = 0 := by simp [RingHom.comp_apply]
  have h₂ : coeff R 2 (cubeC a) = 0 := by simp [RingHom.comp_apply]
  have hC : sqC a = squareLinear R a 0 := by simp [squareLinear]
  change squareLinear R (coeff R 1 (cubeC a * x)) (coeff R 2 (cubeC a * x)) =
    sqC a * squareLinear R (coeff R 1 x) (coeff R 2 x)
  rw [coeff_one_mul, coeff_two_mul, h₀, h₁, h₂, hC, squareLinear_mul]
  simp only [zero_mul, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixShiftDown_smul_cubeConstant433 (a : R) (A : Mat (Ring R)) :
    shift (cubeC a • A) = sqC a • shift A :=
  Matrix.ext (fun i j => shiftDown_mul_cubeConstant433 R a (A i j))

private def squareScaleEntries433 (a : Square R) : Mat (Square R) →+ Mat (Square R) where
  toFun A := a • A
  map_zero' := smul_zero a
  map_add' := smul_add a

def squareMatrixModScalarsScale433 (a : Square R) : Q →+ Q :=
  QuotientAddGroup.map (squareMatrixScalars R ι) (squareMatrixScalars R ι)
    (squareScaleEntries433 R ι a) (by
      rintro _ ⟨b, rfl⟩
      refine ⟨a * b, ?_⟩
      change Matrix.scalar ι (a * b) = a • Matrix.scalar ι b
      ext i j
      simp only [Matrix.scalar_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst j
        simp only [Matrix.diagonal_apply_eq]
      · simp only [Matrix.diagonal_apply_ne _ h, mul_zero])

@[simp] theorem squareMatrixModScalarsScale_mk433 (a : Square R) (A : Mat (Square R)) :
    squareMatrixModScalarsScale433 R ι a (mkQ A) = mkQ (a • A) :=
  rfl

variable {G : Type*} [Group G]

def cubicTwistedConjugation433 (χ : G →* Rˣ) (ρ : G →* GL ι (Ring R))
    (g : G) (A : Mat (Ring R)) : Mat (Ring R) :=
  cubeC ((χ g).val) • ((ρ g).val * A * ((ρ g)⁻¹).val)

theorem cubicTwistedConjugation_mul433 (χ : G →* Rˣ) (ρ : G →* GL ι (Ring R))
    (g h : G) (A : Mat (Ring R)) :
    cubicTwistedConjugation433 R ι χ ρ (g * h) A =
      cubicTwistedConjugation433 R ι χ ρ g (cubicTwistedConjugation433 R ι χ ρ h A) := by
  unfold cubicTwistedConjugation433
  rw [map_mul χ, Units.val_mul, map_mul, map_mul ρ, _root_.mul_inv_rev,
    Units.val_mul, Units.val_mul]
  let a : Ring R := cubeC (χ g).val
  let b : Ring R := cubeC (χ h).val
  let U : Mat (Ring R) := (ρ g).val
  let U' : Mat (Ring R) := ((ρ g)⁻¹).val
  let V : Mat (Ring R) := (ρ h).val
  let V' : Mat (Ring R) := ((ρ h)⁻¹).val
  let Z := V * A * V'
  change (a * b) • (U * V * A * (V' * U')) = a • (U * (b • Z) * U')
  have h₁ : U * (b • Z) = b • (U * Z) := Matrix.mul_smul U b Z
  have h₂ : (b • (U * Z)) * U' = b • (U * Z * U') := Matrix.smul_mul b (U * Z) U'
  rw [h₁, h₂, smul_smul]
  dsimp only [Z]
  simp only [mul_assoc]

theorem cubicTwistedConjugation_sub433 (χ : G →* Rˣ) (ρ : G →* GL ι (Ring R))
    (g : G) (A B : Mat (Ring R)) :
    cubicTwistedConjugation433 R ι χ ρ g (A - B) =
      cubicTwistedConjugation433 R ι χ ρ g A - cubicTwistedConjugation433 R ι χ ρ g B := by
  unfold cubicTwistedConjugation433
  rw [mul_sub, sub_mul, smul_sub]

def dividedTwistedAdjoint433 (χ : G →* Rˣ) (ρ : G →* GL ι (Ring R))
    (A : Mat (Ring R)) (g : G) : Q :=
  mkQ (shift (cubicTwistedConjugation433 R ι χ ρ g A - A))

theorem dividedTwistedAdjoint_cocycle433 (χ : G →* Rˣ) (ρ : G →* GL ι (Ring R))
    (A : Mat (Ring R))
    (hA : ∀ g, ∃ a : R, c₀ (cubicTwistedConjugation433 R ι χ ρ g A - A) = Matrix.scalar ι a)
    (g h : G) :
    dividedTwistedAdjoint433 R ι χ ρ A (g * h) =
      dividedTwistedAdjoint433 R ι χ ρ A g + squareMatrixModScalarsScale433 R ι (sqC (χ g).val)
        (squareScalarAdjointAction R ι (linearGroupReduceSquare R ι (ρ g))
          (dividedTwistedAdjoint433 R ι χ ρ A h)) := by
  let B := cubicTwistedConjugation433 R ι χ ρ h A - A
  have hdiff : cubicTwistedConjugation433 R ι χ ρ (g * h) A - A =
      (cubicTwistedConjugation433 R ι χ ρ g A - A) +
        cubicTwistedConjugation433 R ι χ ρ g B := by
    rw [cubicTwistedConjugation_mul433, show B = _ from rfl, cubicTwistedConjugation_sub433]
    abel
  obtain ⟨b, hb⟩ := hA h
  have hShift : shift (cubicTwistedConjugation433 R ι χ ρ g B) =
      sqC (χ g).val • (red (ρ g).val * shift B * red ((ρ g)⁻¹).val) := by
    unfold cubicTwistedConjugation433
    rw [matrixShiftDown_smul_cubeConstant433, matrixShiftDown_adjoint433 R ι _ _ b hb]
  unfold dividedTwistedAdjoint433
  rw [hdiff, map_add, map_add, hShift]
  change _ + _ = _ + squareMatrixModScalarsScale433 R ι (sqC (χ g).val)
    (squareScalarAdjoint R ι (linearGroupReduceSquare R ι (ρ g)) (mkQ (shift B)))
  rw [squareScalarAdjoint_mk, squareMatrixModScalarsScale_mk433]
  rfl

#print axioms shiftDown_mul_cubeConstant433
#print axioms matrixShiftDown_smul_cubeConstant433
#print axioms squareMatrixModScalarsScale_mk433
#print axioms cubicTwistedConjugation_mul433
#print axioms dividedTwistedAdjoint_cocycle433

end TruncatedPolynomialCube433
