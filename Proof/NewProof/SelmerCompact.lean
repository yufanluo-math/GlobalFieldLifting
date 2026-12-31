module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerRational

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Compact bounds from restriction to the principal subgroup. -/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit Diagonal

variable {R E Γ I n : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Infinite R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
  [DecidableEq I] [Fintype I] [DecidableEq n] [Fintype n]
  {π : R} {i : n} (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R]

/-- Either of the two integral representations in Lemma 10.2 is allowed.
The identification with the scalar quotient is over the fraction field
and only on the normal subgroup. -/
theorem bound_of_principal {U : Type} [Fintype U] [DecidableEq U]
    (hπ : Irreducible π) (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hp : Continuous (algebraMap ℤ_[p] R))
    (hE : Continuous (algebraMap R E)) (ρ : Γ →* GL I R) (hρ : Continuous ρ)
    (g : U → Γ) (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    (A : OnPrincipal ((GeneralLinearGroup.map (algebraMap R E)).comp ρ) π i) :
    ∃ b, CompactBound ρ π b := by
  refine compact_bound hπ adic hρ g hg hE ?_ ?_
  · intro x hx
    exact A.fixed hπ x (fun h => hx (A.u h))
  · intro f hf _ hf'
    exact normal_vanishing _ A.u A.continuous A.normal (A.fixed hπ)
      (A.restricted p hπ hinj hp hE) f hf hf'

#print axioms bound_of_principal
end NewProof.Selmer
