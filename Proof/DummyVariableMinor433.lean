module

public import FormalExtraVariable433
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {R σ J : Type*} [CommRing R] [Fintype J] [DecidableEq J]

/-- Include the old multivariate power series into the ring with one
dedicated additional variable. -/
def unchangedFormalEquation433 : MvPowerSeries σ R →+* MvPowerSeries (Option σ) R :=
  (MvPowerSeries.optionEquivLeft σ R).symm.toRingHom.comp PowerSeries.C

/-- A full-size Jacobian minor surviving in the extended quotient already
comes from a full-size minor of the old Jacobian and survives in the old
quotient. This is the descent needed when the Jacobian criterion distinguishes
a formal variable introduced only for that criterion. -/
theorem original_jacobian_minor_of_dummy_variable_minor
    (I : Ideal (MvPowerSeries σ R)) (F : J → MvPowerSeries σ R)
    (c : J ↪ Option σ)
    (h : (Matrix.of fun i j => MvPowerSeries.pderiv (R := R) (c j)
      (unchangedFormalEquation433 (F i))).det ∉ I.map unchangedFormalEquation433) :
    ∃ d : J ↪ σ, (Matrix.of fun i j => MvPowerSeries.pderiv (R := R) (d j) (F i)).det ∉ I := by
  classical
  have hsome (j : J) : ∃ i : σ, c j = some i := by
    cases hc : c j with
    | some i => exact ⟨i, rfl⟩
    | none =>
      exfalso
      apply h
      rw [Matrix.det_eq_zero_of_column_eq_zero j]
      · exact Ideal.zero_mem _
      · intro i
        change MvPowerSeries.pderiv (R := R) (c j) (unchangedFormalEquation433 (F i)) = 0
        rw [hc]
        exact pderiv_extra_variable_eq_zero (F i)
  choose d hd using hsome
  have hinj : Function.Injective d := by
    intro j j' hj
    apply c.injective
    rw [hd j, hd j', hj]
  refine ⟨⟨d, hinj⟩, fun hm => h ?_⟩
  let M : Matrix J J (MvPowerSeries σ R) := Matrix.of fun i j =>
    MvPowerSeries.pderiv (R := R) (d j) (F i)
  have hmat : (Matrix.of fun i j => MvPowerSeries.pderiv (R := R) (c j)
        (unchangedFormalEquation433 (F i))) = M.map unchangedFormalEquation433 := by
    apply Matrix.ext
    intro i j
    change MvPowerSeries.pderiv (R := R) (c j) (unchangedFormalEquation433 (F i)) =
      unchangedFormalEquation433 (MvPowerSeries.pderiv (R := R) (d j) (F i))
    rw [hd j]
    exact pderiv_original_variable_after_adjoining (F i) (d j)
  rw [hmat]
  change (unchangedFormalEquation433.mapMatrix M).det ∈ I.map unchangedFormalEquation433
  rw [← RingHom.map_det]
  exact Ideal.mem_map_of_mem _ hm

#print axioms unchangedFormalEquation433
#print axioms original_jacobian_minor_of_dummy_variable_minor

end LiftingCharZero.PadicFixedDeterminant
