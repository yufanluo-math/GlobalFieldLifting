module

public import NewProof.WindowAlgebra
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The lattice and family of §9 in literal matrix coordinates.
At width r the allowed cochains are the reductions of the single
integral lattice at the centre. Each member has its own integral
lattice with precisely the same reductions through the stated width. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

abbrev Cochain (G ι R : Type) := G → Matrix ι ι R

def matrixCobound (σ : G →* GL ι R) (B : Matrix ι ι R) : Cochain G ι R :=
  fun g => B - (σ g).val * B * (σ g)⁻¹.val

def modCochain (π : R) (r : ℕ) (z : Cochain G ι R) :
    Cochain G ι (PrincipalAdicQuotient π r) := fun g => (principalAdicMk π r).mapMatrix (z g)

/-- A saturated finite free lattice of continuous trace-zero cocycles. -/
structure Lattice (π : R) (t : ℕ) (σ : G →* GL ι R) where
  Z : Submodule R (Cochain G ι R)
  finite : Module.Finite R Z
  free : Module.Free R Z
  rank : Module.finrank R Z = t
  continuous : ∀ z ∈ Z, Continuous z
  trace : ∀ z ∈ Z, ∀ g, (z g).trace = 0
  cocycle : ∀ z ∈ Z, ∀ g h, z (g*h) = z g + (σ g).val * z h * (σ g)⁻¹.val
  saturated : ∀ z : Cochain G ι R, π • z ∈ Z → z ∈ Z
  cobound : ∀ B : Matrix ι ι R, matrixCobound σ B ∈ Z

/-- Equation (family) written using the integral representative z. -/
def Corrects (π : R) (a r : ℕ) (z : Cochain G ι R) (σ τ : G →* GL ι R) : Prop :=
  ∀ g, (principalAdicMk π (a+r)).mapMatrix ((τ g).val * (σ g)⁻¹.val) =
    (principalAdicMk π (a+r)).mapMatrix (1 + π^a • z g)

/-- A single-place family through the specified centre. The correction
uses z at the centre for every member since reductions coincide. -/
structure Family (π : R) (width depth rank : ℕ) (σ₀ : G →* GL ι R) where
  deep : width ≤ depth
  members : Set (G →* GL ι R)
  center : σ₀ ∈ members
  continuous : ∀ σ ∈ members, Continuous σ
  det : ∀ σ ∈ members, ∀ g, GeneralLinearGroup.det (σ g) = GeneralLinearGroup.det (σ₀ g)
  congr : ∀ σ ∈ members, ∀ g, GeneralLinearGroup.map (principalAdicMk π width) (σ g) =
    GeneralLinearGroup.map (principalAdicMk π width) (σ₀ g)
  lattice : Lattice π rank σ₀
  constant : ∀ σ ∈ members, ∃ L : Lattice π rank σ, ∀ r ≤ width,
    modCochain π r '' (L.Z : Set (Cochain G ι R)) = modCochain π r '' (lattice.Z : Set (Cochain G ι R))
  correct : ∀ σ ∈ members, ∀ a, depth ≤ a → ∀ r ≤ width, ∀ z ∈ lattice.Z,
    ∃ τ ∈ members, Corrects π a r z σ τ

end NewProof.Local
