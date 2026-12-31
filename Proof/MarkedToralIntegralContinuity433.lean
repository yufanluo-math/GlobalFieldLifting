module
public import Mathlib

public import MarkedToralIntegralFamily433
public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section


/-! All finite matrix reductions of the original continuous integral
local plan are locally constant for the intrinsic compact DVR topology. -/
noncomputable section
namespace LiftingAudit
open Matrix
attribute [local instance] Fintype.ofFinite
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option hygiene false
variable {O I : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] [Fintype I] [DecidableEq I]

theorem markedToral_finiteReductionLocallyConstant433 (π : O) (hπ : Irreducible π) (m : ℕ) :
    IsLocallyConstant (GeneralLinearGroup.map (n := I) (principalAdicMk π m)) := by
  let J := (principalAdicIdeal π)^m
  have hj : IsOpen (J : Set O) := by
    change IsOpen (((Ideal.span ({π} : Set O))^m : Ideal O) : Set O)
    rw [← hπ.maximalIdeal_eq]
    exact IsLocalRing.isOpen_maximalIdeal_pow O m
  let : DiscreteTopology (PrincipalAdicQuotient π m) := QuotientAddGroup.discreteTopology hj
  let : DiscreteTopology (Matrix I I (PrincipalAdicQuotient π m)) :=
    inferInstanceAs (DiscreteTopology (I → I → PrincipalAdicQuotient π m))
  have hq : Continuous (principalAdicMk π m) := continuous_quot_mk
  have hm : Continuous (fun U : GL I O => (principalAdicMk π m).mapMatrix U.val) := by
    apply continuous_matrix
    intro i j
    exact hq.comp ((continuous_apply j).comp ((continuous_apply i).comp (Units.continuous_val (M := Matrix I I O))))
  have hl := (IsLocallyConstant.iff_continuous _).mpr hm
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro U
  filter_upwards [hl.eventually_eq U] with V hv
  exact Units.ext hv

#print axioms markedToral_finiteReductionLocallyConstant433
end LiftingAudit
