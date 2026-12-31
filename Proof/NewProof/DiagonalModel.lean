module

public import NewProof.DiagonalTopology
public import PrincipalAdicDepthShift
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries LiftingAudit
open scoped PowerSeries.WithPiTopology

universe u
variable {k : Type u} [Field k] [Finite k] [TopologicalSpace k] [DiscreteTopology k]
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n)

def principalUnit (k : Type u) [Field k] : k⟦X⟧ˣ :=
  (unit_small (series_maximal (k := k)) 1).unit

omit [Finite k] [TopologicalSpace k] [DiscreteTopology k] in
theorem principalUnit_val : (principalUnit k).val = 1 + X := by
  change 1 + X * (1 : k⟦X⟧) = _
  rw [mul_one]

abbrev model (k : Type u) [Field k] [TopologicalSpace k] [DiscreteTopology k] (i₀ : n) :=
  ambient (X : k⟦X⟧) i₀ (principalUnit k)

abbrev Level (k : Type u) [Field k] (j : ℕ) := PrincipalAdicQuotient (X : k⟦X⟧) j

omit [Finite k] in
theorem level_discrete (j : ℕ) : DiscreteTopology (Level k j) :=
  QuotientAddGroup.discreteTopology (N := ((Ideal.span {(X : k⟦X⟧)})^j).toAddSubgroup)
    ((isAdic_iff.mp series_adic).1 j)

omit [Finite k] [DiscreteTopology k] in
theorem level_continuous (j : ℕ) : Continuous (algebraMap k⟦X⟧ (Level k j)) :=
  QuotientAddGroup.continuous_mk (N := ((Ideal.span {(X : k⟦X⟧)})^j).toAddSubgroup)

abbrev levelRep {H : Subgroup (GL n k⟦X⟧)} (j : ℕ) :=
  inclusion H (algebraMap k⟦X⟧ (Level k j))

end NewProof.Diagonal
