module

public import TruncatedSquareScalarAdjointCoordinates433

@[expose] public section


/-! Conjugation of an actual first-order shear transports its first
matrix coefficient by the residual matrix of the conjugating unit. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Matrix Polynomial

set_option Elab.async false
set_option maxHeartbeats 720000

variable (R : Type*) [CommRing R]

def squareConstantCoeff433 : Square R →+* R where
  toFun := squareCoeff R 0
  map_zero' := map_zero (squareCoeff R 0)
  map_one' := by
    change (1 : Polynomial R).coeff 0 = 1
    simp
  map_add' := map_add (squareCoeff R 0)
  map_mul' := squareCoeff_zero_mul R

@[simp] theorem squareConstantCoeff_apply433 (a : Square R) :
    squareConstantCoeff433 R a = squareCoeff R 0 a := rfl

theorem squareConstantCoeff_reduce433 (a : Ring R) :
    squareConstantCoeff433 R (reduceSquare R a) = constantCoeff R a := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective a
  change mk R f = a at hf
  rw [← hf, reduceSquare_mk, squareConstantCoeff_apply433, squareCoeff_mk,
    constantCoeff_apply, coeff_mk]
  rfl

variable (k : Type*) [Field k]

local notation "Mat" => Matrix (Fin 2) (Fin 2) k
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) (Square k)
local notation "jet" => matrixOfSquareCoefficients k (Fin 2)
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

def rankTwoSquareResidual433 : GL (Fin 2) (Square k) →* GL (Fin 2) k :=
  GeneralLinearGroup.map (squareConstantCoeff433 k)

theorem rankTwoSquareResidual_val433 (g : GL (Fin 2) (Square k)) :
    (rankTwoSquareResidual433 k g).val = coeff₀ g.val := rfl

theorem rankTwoSquareResidual_jet433 (g : GL (Fin 2) (Square k)) :
    let s := rankTwoSquareResidual433 k g
    let c := coeff₁ g.val * (s⁻¹).val
    g.val = jet s.val (c * s.val) := by
  dsimp only
  let s := rankTwoSquareResidual433 k g
  change g.val = jet s.val (coeff₁ g.val * (s⁻¹).val * s.val)
  rw [mul_assoc, show (s⁻¹).val * s.val = 1 from s.inv_val, mul_one]
  apply squareMatrixCoefficients_ext k (Fin 2)
  · exact (mapSquareCoeff_zero_matrixOf k (Fin 2) s.val (coeff₁ g.val)).symm
  · exact (mapSquareCoeff_one_matrixOf k (Fin 2) s.val (coeff₁ g.val)).symm

theorem rankTwoSquare_shearFirstCoeff_conj433 (g h : GL (Fin 2) (Square k)) (C : Mat)
    (hh : h.val = jet 1 C) :
    let s := rankTwoSquareResidual433 k g
    coeff₁ (g * h * g⁻¹).val = s.val * C * (s⁻¹).val := by
  have hInverse : coeff₀ g.val * coeff₁ (g⁻¹).val + coeff₁ g.val * coeff₀ (g⁻¹).val = 0 := by
    rw [← squareMatrixCoeff_one_mul, show g.val * (g⁻¹).val = 1 from g.val_inv,
      ← matrixOfSquareCoefficients_one k (Fin 2), mapSquareCoeff_one_matrixOf]
  dsimp only
  rw [← map_inv (rankTwoSquareResidual433 k)]
  change coeff₁ (g.val * h.val * (g⁻¹).val) = coeff₀ g.val * C * coeff₀ (g⁻¹).val
  rw [hh, squareMatrixCoeff_one_mul, squareMatrixCoeff_zero_mul, squareMatrixCoeff_one_mul,
    mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf, mul_one, mul_one, add_mul,
    add_left_comm, hInverse, add_zero]

#print axioms squareConstantCoeff_reduce433
#print axioms rankTwoSquareResidual_jet433
#print axioms rankTwoSquare_shearFirstCoeff_conj433

end TruncatedPolynomialCube433
