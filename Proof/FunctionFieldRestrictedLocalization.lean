module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GroundTheory.ProfiniteCohomology.RestrictedRamification.LocalMaps
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section


noncomputable section

namespace LiftingAudit.FunctionFieldRestrictedLocalization

open IsDedekindDomain GroundTheory.ProfCoh

universe u

variable (K : Type u) [Field K] (P : Type u)

abbrev Absolute := Gal(SeparableClosure K/K)

/-- The inertia subgroup of an actual valuation on the separable closure,
inside the global absolute Galois group. -/
def inertia (w : ValuationSubring (SeparableClosure K)) : Subgroup (Absolute K) :=
  (w.inertiaSubgroup K).map (w.decompositionSubgroup K).subtype

variable (valuations : P → ValuationSubring (SeparableClosure K)) (S : Set P)

/-- The same closed normal inertia kernel as the manuscript's valuation
presentation of restricted ramification. -/
def ramificationKernel : Subgroup (Absolute K) :=
  (Subgroup.normalClosure
    {g | ∃ v, v ∉ S ∧ g ∈ inertia K (valuations v)}).topologicalClosure

instance : (ramificationKernel K P valuations S).Normal := Subgroup.is_normal_topologicalClosure _

abbrev Restricted := Absolute K ⧸ ramificationKernel K P valuations S

/-- The canonical projection is a continuous group homomorphism for the
Krull and quotient topologies. -/
def projection : Absolute K →ₜ* Restricted K P valuations S :=
  ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

/-- All outside inertia subgroups vanish under the restriction quotient. -/
theorem projection_inertia (v : P) (hv : v ∉ S) {g : Absolute K}
    (hg : g ∈ inertia K (valuations v)) : projection K P valuations S g = 1 :=
  (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨v, hv, hg⟩))

variable (A : Type u) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
  (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ωv" => SeparableClosure F

local instance : Algebra K (SeparableClosure (v.adicCompletion K)) :=
  IntermediateField.algebra' (R' := K)
    (separableClosure (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)))

local instance : IsScalarTower K (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) :=
  IntermediateField.isScalarTower (R := K)
    (separableClosure (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)))

/-- A chosen embedding into the separable closure of the actual completion. -/
def closureEmbedding : SeparableClosure K →ₐ[K] Ωv := by
  letI : IsSepClosed Ωv := IsSepClosure.sep_closed F
  exact IsSepClosed.lift

/-- Restriction from the completion to the actual absolute group, with
the continuous homomorphism as used by the GroundTheory cochains. -/
def absoluteLocalization : Gal(Ωv/F) →ₜ* Absolute K :=
  ⟨decompHom F (closureEmbedding K A v), continuous_decompHom (closureEmbedding K A v)⟩

/-- The chosen completion restriction followed by the valuation-defined
ramification quotient. -/
def localization : Gal(Ωv/F) →ₜ* Restricted K P valuations S :=
  (projection K P valuations S).comp (absoluteLocalization K A v)

/-- Pointwise verification of the actual restriction of field automorphisms. -/
theorem absoluteLocalization_apply (g : Gal(Ωv/F)) (x : SeparableClosure K) :
    closureEmbedding K A v (absoluteLocalization K A v g x) = g (closureEmbedding K A v x) :=
  decompHom_apply (closureEmbedding K A v) g x

#print axioms projection_inertia
#print axioms localization
#print axioms absoluteLocalization_apply

end LiftingAudit.FunctionFieldRestrictedLocalization
