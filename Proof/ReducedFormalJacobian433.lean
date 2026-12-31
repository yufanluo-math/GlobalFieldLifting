module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open MvPowerSeries

variable {R S σ J : Type*} [CommRing R] [CommRing S]

/-- Reduction of the coefficients commutes with the actual partial derivative,
including in positive characteristic. -/
theorem map_pderiv (r : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map r (pderiv (R := R) i f) = pderiv (R := S) i (MvPowerSeries.map r f) := by
  ext n
  simp only [coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]

/-- The formal determinant of the Jacobian in the selected columns. -/
def selectedJacobianMinor [Fintype J] [DecidableEq J]
    (columns : J → σ) (F : J → MvPowerSeries σ R) : MvPowerSeries σ R :=
  (Matrix.of fun j i => pderiv (R := R) (columns i) (F j)).det

/-- The formal minor under the coefficient map is the minor of the actual
coefficient-mapped equations. -/
theorem map_selectedJacobianMinor [Fintype J] [DecidableEq J] (r : R →+* S)
    (columns : J → σ) (F : J → MvPowerSeries σ R) :
    MvPowerSeries.map r (selectedJacobianMinor columns F) =
      selectedJacobianMinor columns (fun j => MvPowerSeries.map r (F j)) := by
  unfold selectedJacobianMinor
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  exact map_pderiv r (columns i) (F j)

#print axioms map_pderiv
#print axioms map_selectedJacobianMinor

end LiftingCharZero.FormalArc
