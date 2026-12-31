module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Tuples on marked generators. To construct integral cocycles it is
enough to realize each target at each precision at some sufficiently
large starting depth. To correct actual representations one needs a
uniform depth through the prescribed width. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι]

def CorrectsOn (π : R) (a r : ℕ) (gen : β → G) (z : Cochain β ι R)
    (σ τ : G →* GL ι R) : Prop :=
  ∀ i, (principalAdicMk π (a+r)).mapMatrix ((τ (gen i)).val * (σ (gen i))⁻¹.val) =
    (principalAdicMk π (a+r)).mapMatrix (1 + π^a • z i)

structure GeneratorFamily (π : R) (width depth rank : ℕ) (gen : β → G) (σ₀ : G →* GL ι R) where
  deep : width ≤ depth
  dense : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤
  members : Set (G →* GL ι R)
  center : σ₀ ∈ members
  continuous : ∀ σ ∈ members, Continuous σ
  det : ∀ σ ∈ members, ∀ g, GeneralLinearGroup.det (σ g) = GeneralLinearGroup.det (σ₀ g)
  congr : ∀ σ ∈ members, ∀ i, GeneralLinearGroup.map (principalAdicMk π width) (σ (gen i)) =
    GeneralLinearGroup.map (principalAdicMk π width) (σ₀ (gen i))
  L : ∀ σ ∈ members, Submodule R (Cochain β ι R)
  dim : ∀ σ h, Module.finrank R (L σ h) = rank
  saturated : ∀ σ h z, π • z ∈ L σ h → z ∈ L σ h
  cobound : ∀ σ h (B : Matrix ι ι R), (matrixCobound σ B ∘ gen) ∈ L σ h
  constant : ∀ σ h r, r ≤ width →
    modCochain π r '' (L σ h : Set (Cochain β ι R)) =
      modCochain π r '' (L σ₀ center : Set (Cochain β ι R))
  approximate : ∀ σ h r, ∀ z ∈ L σ h, ∃ a, r ≤ a ∧ ∃ τ ∈ members, CorrectsOn π a r gen z σ τ
  correct : ∀ σ h a, depth ≤ a → ∀ r ≤ width, ∀ z ∈ L σ h,
    ∃ τ ∈ members, CorrectsOn π a r gen z σ τ

end NewProof.Local
