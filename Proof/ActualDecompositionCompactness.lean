module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FunctionFieldRestrictedLocalization
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section


/-! Finite agreement on the actual normal cutouts implies a single
absolute lift along the canonical completion restriction. -/
noncomputable section

namespace LiftingAudit.ActualDecompositionCompactness

open IsDedekindDomain FunctionFieldRestrictedLocalization
open scoped Topology

set_option quotPrecheck false
set_option maxHeartbeats 2300000

universe u
variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure K
local notation "ℓ" => absoluteLocalization K R v

theorem exists_actual_absolute_lift_of_finite_lifts (σ : Gal(Ω/K))
    (h : ∀ (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E],
      ∃ g : Gal(SeparableClosure F/F),
        AlgEquiv.restrictNormalHom E (ℓ g) = AlgEquiv.restrictNormalHom E σ) :
    ∃ g : Gal(SeparableClosure F/F), ℓ g = σ := by
  have hclosed : IsClosed (Set.range ℓ) := (isCompact_range (absoluteLocalization K R v).continuous).isClosed
  have hcl : σ ∈ closure (Set.range ℓ) := by
    rw [mem_closure_iff_nhds_one]
    intro U hU
    obtain ⟨E, hDim, hNorm, hEU⟩ := (krullTopology_mem_nhds_one_iff_of_normal K Ω U).mp hU
    let : FiniteDimensional K E := hDim
    let : Normal K E := hNorm
    obtain ⟨g, hg⟩ := h E
    refine ⟨ℓ g, ⟨g, rfl⟩, hEU ?_⟩
    change (ℓ g) / σ ∈ E.fixingSubgroup
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_div, hg, div_self']
  rw [hclosed.closure_eq] at hcl
  exact hcl

#print axioms exists_actual_absolute_lift_of_finite_lifts

end LiftingAudit.ActualDecompositionCompactness
