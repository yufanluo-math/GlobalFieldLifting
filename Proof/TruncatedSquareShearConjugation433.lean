module

public import TruncatedSquareRankTwoShearConjugation433

@[expose] public section


/-! A square shear in any finite matrix rank transforms by the
constant coefficient of the original conjugating unit. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 850000

variable (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "jet" => matrixOfSquareCoefficients k ι
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

def squareMatrixResidual433 : GL ι (Square k) →* GL ι k :=
  GeneralLinearGroup.map (squareConstantCoeff433 k)

theorem squareMatrixResidual_val433 (g : GL ι (Square k)) :
    (squareMatrixResidual433 k ι g).val = coeff₀ g.val := rfl

theorem squareMatrixResidual_reduce433 (g : GL ι (Ring k)) :
    squareMatrixResidual433 k ι (linearGroupReduceSquare k ι g) =
      GeneralLinearGroup.map (constantCoeff k) g := by
  apply GeneralLinearGroup.ext
  intro i j
  exact squareConstantCoeff_reduce433 k (g.val i j)

theorem square_shearFirstCoeff_conj433 (g h : GL ι (Square k)) (C : Mat)
    (hh : h.val = jet 1 C) :
    let s := squareMatrixResidual433 k ι g
    coeff₁ (g * h * g⁻¹).val = s.val * C * (s⁻¹).val := by
  have hInverse : coeff₀ g.val * coeff₁ (g⁻¹).val + coeff₁ g.val * coeff₀ (g⁻¹).val = 0 := by
    rw [← squareMatrixCoeff_one_mul, show g.val * (g⁻¹).val = 1 from g.val_inv,
      ← matrixOfSquareCoefficients_one k ι, mapSquareCoeff_one_matrixOf]
  dsimp only
  rw [← map_inv (squareMatrixResidual433 k ι)]
  change coeff₁ (g.val * h.val * (g⁻¹).val) = coeff₀ g.val * C * coeff₀ (g⁻¹).val
  rw [hh, squareMatrixCoeff_one_mul, squareMatrixCoeff_zero_mul, squareMatrixCoeff_one_mul,
    mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf, mul_one, mul_one, add_mul,
    add_left_comm, hInverse, add_zero]

#print axioms squareMatrixResidual_reduce433
#print axioms square_shearFirstCoeff_conj433

end TruncatedPolynomialCube433
