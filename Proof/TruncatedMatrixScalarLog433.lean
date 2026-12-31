module

public import TruncatedMatrixLogDerivative433

@[expose] public section


/-! Quotient the square matrices by the actual additive subgroup of scalars.
Conjugation and the logarithmic cocycle descend to this quotient. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1000000

variable (R ι : Type*) [CommRing R] [Fintype ι] [DecidableEq ι]

local notation "Mat₂" => Matrix ι ι (Square R)

def squareMatrixScalars : AddSubgroup Mat₂ :=
  (Matrix.scalar ι : Square R →+* Mat₂).toAddMonoidHom.range

abbrev SquareMatrixModScalars := Mat₂ ⧸ squareMatrixScalars R ι

def squareMatrixModScalarsMk : Mat₂ →+ SquareMatrixModScalars R ι :=
  QuotientAddGroup.mk' (squareMatrixScalars R ι)

private def squareMatrixAdjoint (g : GL ι (Square R)) : Mat₂ →+ Mat₂ where
  toFun A := g.val * A * (g⁻¹).val
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' A B := by rw [mul_add, add_mul]

private theorem squareMatrixAdjoint_preservesScalars (g : GL ι (Square R)) :
    squareMatrixScalars R ι ≤ (squareMatrixScalars R ι).comap (squareMatrixAdjoint R ι g) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  change Matrix.scalar ι a = g.val * Matrix.scalar ι a * (g⁻¹).val
  rw [← Matrix.scalar_comm a (Commute.all a) g.val, mul_assoc,
    show g.val * (g⁻¹).val = 1 from g.val_inv, mul_one]

def squareScalarAdjoint (g : GL ι (Square R)) :
    SquareMatrixModScalars R ι →+ SquareMatrixModScalars R ι :=
  QuotientAddGroup.map (squareMatrixScalars R ι) (squareMatrixScalars R ι)
    (squareMatrixAdjoint R ι g) (squareMatrixAdjoint_preservesScalars R ι g)

@[simp] theorem squareScalarAdjoint_mk (g : GL ι (Square R)) (A : Mat₂) :
    squareScalarAdjoint R ι g (squareMatrixModScalarsMk R ι A) =
      squareMatrixModScalarsMk R ι (g.val * A * (g⁻¹).val) := rfl

/-- The actual square general linear group acts by additive conjugation
on its matrices modulo scalars. -/
def squareScalarAdjointAction : GL ι (Square R) →* AddMonoid.End (SquareMatrixModScalars R ι) where
  toFun := squareScalarAdjoint R ι
  map_one' := by
    ext x
    obtain ⟨A, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars R ι) x
    change squareScalarAdjoint R ι 1 (squareMatrixModScalarsMk R ι A) =
      squareMatrixModScalarsMk R ι A
    rw [squareScalarAdjoint_mk]
    change squareMatrixModScalarsMk R ι ((1 : Mat₂) * A * 1) = _
    rw [one_mul, mul_one]
  map_mul' g h := by
    ext x
    obtain ⟨A, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars R ι) x
    change squareScalarAdjoint R ι (g * h) (squareMatrixModScalarsMk R ι A) =
      squareScalarAdjoint R ι g (squareScalarAdjoint R ι h (squareMatrixModScalarsMk R ι A))
    simp only [squareScalarAdjoint_mk]
    congr 1
    rw [_root_.mul_inv_rev]
    change (g.val * h.val) * A * ((h⁻¹).val * (g⁻¹).val) =
      g.val * (h.val * A * (h⁻¹).val) * (g⁻¹).val
    simp only [mul_assoc]

def scalarMatrixLogDerivativeSquare (A : GL ι (Ring R)) : SquareMatrixModScalars R ι :=
  squareMatrixModScalarsMk R ι (matrixLogDerivativeSquare R ι A)

theorem scalarMatrixLogDerivativeSquare_mul (A B : GL ι (Ring R)) :
    scalarMatrixLogDerivativeSquare R ι (A * B) = scalarMatrixLogDerivativeSquare R ι A +
      squareScalarAdjointAction R ι (linearGroupReduceSquare R ι A)
        (scalarMatrixLogDerivativeSquare R ι B) := by
  unfold scalarMatrixLogDerivativeSquare
  change squareMatrixModScalarsMk R ι (matrixLogDerivativeSquare R ι (A * B)) =
    squareMatrixModScalarsMk R ι (matrixLogDerivativeSquare R ι A) +
      squareScalarAdjoint R ι (linearGroupReduceSquare R ι A)
        (squareMatrixModScalarsMk R ι (matrixLogDerivativeSquare R ι B))
  rw [matrixLogDerivativeSquare_mul, map_add, squareScalarAdjoint_mk]

theorem scalarMatrixLogDerivativeSquare_comp_cocycle {G : Type*} [Group G]
    (ρ : G →* GL ι (Ring R)) (g h : G) :
    scalarMatrixLogDerivativeSquare R ι (ρ (g * h)) =
      scalarMatrixLogDerivativeSquare R ι (ρ g) +
        squareScalarAdjointAction R ι (linearGroupReduceSquare R ι (ρ g))
          (scalarMatrixLogDerivativeSquare R ι (ρ h)) := by
  rw [map_mul, scalarMatrixLogDerivativeSquare_mul]

#print axioms squareScalarAdjoint_mk
#print axioms squareScalarAdjointAction
#print axioms scalarMatrixLogDerivativeSquare_mul
#print axioms scalarMatrixLogDerivativeSquare_comp_cocycle

end TruncatedPolynomialCube433
