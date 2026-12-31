module

public import PrincipalAdicDepthShift
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section


/-! The manuscript gives full continuous local lifts over the valuation
ring. Their actual finite reductions are locally constant. -/
noncomputable section
namespace LiftingAudit
open Matrix Topology Filter
set_option Elab.async false
set_option maxHeartbeats 650000
variable {R : Type*} [CommRing R] [TopologicalSpace R] (π : R)
  (h : IsAdic (principalAdicIdeal π))

include h in
theorem commonError_adicMk_locallyConstant433 (m : ℕ) :
    IsLocallyConstant (principalAdicMk π m : R → PrincipalAdicQuotient π m) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  filter_upwards [(h.hasBasis_nhds x).mem_of_mem (i := m) trivial] with y hy
  obtain ⟨t,ht,rfl⟩ := hy
  change principalAdicMk π m (x + t) = principalAdicMk π m x
  rw [map_add, (Ideal.Quotient.eq_zero_iff_mem).2 ht, add_zero]

include h in
theorem commonError_fullLift_reduction433 {L I : Type*} [TopologicalSpace L] [Fintype I]
    [DecidableEq I] (σ : L → GL I R) (hσ : Continuous σ) (m : ℕ) :
    IsLocallyConstant (fun g => GeneralLinearGroup.map (principalAdicMk π m) (σ g)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have atEntry (i j : I) : ∀ᶠ y in 𝓝 x,
      principalAdicMk π m ((σ y).val i j) = principalAdicMk π m ((σ x).val i j) :=
    (IsLocallyConstant.iff_eventually_eq _).1
      ((commonError_adicMk_locallyConstant433 π h m).comp_continuous
        ((continuous_apply_apply i j).comp ((Units.continuous_val (M := Matrix I I R)).comp hσ))) x
  have allEntries : ∀ᶠ y in 𝓝 x, ∀ i j : I,
      principalAdicMk π m ((σ y).val i j) = principalAdicMk π m ((σ x).val i j) :=
    Filter.eventually_all.2 (fun i => Filter.eventually_all.2 (atEntry i))
  filter_upwards [allEntries] with y hy
  exact Units.ext (Matrix.ext hy)

#print axioms commonError_adicMk_locallyConstant433
#print axioms commonError_fullLift_reduction433
end LiftingAudit
