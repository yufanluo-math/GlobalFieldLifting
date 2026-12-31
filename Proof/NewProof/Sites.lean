module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Auxiliary prime labels for §§5–8. A frame records a prolongation,
a tame generator, and a Frobenius lift. The finite exclusions always
refer to primes downstairs. -/
namespace NewProof
structure Sites (G P B : Type) [Group G] where
  prime : B → P
  decomp : B → Subgroup G
  inertia : B → Subgroup G
  φ : B → G
  τ : B → G
  ile : ∀ b, inertia b ≤ decomp b
  φmem : ∀ b, φ b ∈ decomp b
  τmem : ∀ b, τ b ∈ inertia b
  shift : B → ℤ → B
  shift_prime : ∀ b z, prime (shift b z) = prime b
  shift_decomp : ∀ b z, decomp (shift b z) = decomp b
  shift_inertia : ∀ b z, inertia (shift b z) = inertia b
  shift_φ : ∀ b z, φ (shift b z) = φ b * τ b ^ z
  shift_τ : ∀ b z, τ (shift b z) = τ b

namespace Sites
variable {G P B E : Type} [Group G] [Group E] (X : Sites G P B)

/-- The value of a representation on all prolongations of every prime outside S. -/
def Supported (S : Finset P) (ρ : G →* E) : Prop :=
  ∀ b : B, X.prime b ∉ S → ∀ g ∈ X.inertia b, ρ g = 1

def ConjugateAt (N : Subgroup E) (ρ ρ' : G →* E) (b : B) : Prop :=
  ∃ k ∈ N, ∀ g ∈ X.decomp b, ρ' g = k * ρ g * k⁻¹

def FixedAt (ρ ρ' : G →* E) (b : B) : Prop :=
  ∀ g ∈ X.decomp b, ρ' g = ρ g

def Distinct {J : Type} (f : J → B) : Prop := Function.Injective (X.prime ∘ f)

def Avoids {J : Type} (f : J → B) (S : Finset P) : Prop := ∀ i, X.prime (f i) ∉ S

def Split (K : Subgroup G) (b : B) : Prop := X.decomp b ≤ K

end Sites
end NewProof
