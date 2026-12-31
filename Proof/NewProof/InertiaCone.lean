module

public import NewProof.InertiaTests

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Compact cochains in coordinates for §5.1. We pull cochains on
G_{K,S} to the absolute group and express descent by right invariance
under all outside inertia groups. With all prolongations represented,
this is equivalent, by continuity, to descent through their closed
normal closure. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)


def Supported₁ {T : Type} (X : Sites G P B) (S : Finset P) (f : G → T) : Prop :=
  ∀ r, X.prime r ∉ S → ∀ a ∈ X.inertia r, ∀ x, f (x*a) = f x

def Supported₂ {T : Type} (X : Sites G P B) (S : Finset P) (c : G → G → T) : Prop :=
  ∀ r, X.prime r ∉ S → ∀ a ∈ X.inertia r, ∀ x y, c (x*a) y = c x y ∧ c x (y*a) = c x y

def TwoCycle (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (c : G → G → M) : Prop :=
  ∀ g h k, ρ (σ g) (c h k) - c (g*h) k + c g (h*k) - c g h = 0

def LocalError (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (c : G → G → M) (r : B) (b : X.decomp r → M) : Prop :=
  ∀ g h : X.decomp r, ρ (σ g) (b h) - b (g*h) + b g = -c g h

abbrev Locals (X : Sites G P B) (t : L → B) (M : Type) :=
  ∀ i, X.decomp (t i) → M

def places (X : Sites G P B) [DecidableEq P] (t : L → B) := univ.image (X.prime ∘ t)

variable [DecidableEq P]

structure Cone (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (t : L → B) (c : G → G → M) (b : Locals X t M) : Prop where
  lc : IsLocallyConstant (Function.uncurry c)
  support : Supported₂ X (places X t) c
  dc : TwoCycle σ ρ c
  local_lc : ∀ i, IsLocallyConstant (b i)
  db : ∀ i, LocalError X σ ρ c (t i) (b i)
  normalized : ∀ g, c 1 g = 0 ∧ c g 1 = 0
  local_norm : ∀ i, b i 1 = 0

def Exact (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (t : L → B) (c : G → G → M) (b : Locals X t M) : Prop :=
  ∃ (f : G → M) (a : L → M), IsLocallyConstant f ∧ Supported₁ X (places X t) f ∧
    (∀ g h, c g h = ρ (σ g) (f h) - f (g*h) + f g) ∧
    ∀ i, ∀ g : X.decomp (t i), b i g = -f g - (ρ (σ g) (a i) - a i)

/-- Evaluation against a translated dual vector. -/
def ev (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (g : G) (w : Vd) (v : M) : A := (χ (σ g) : A) * w (ρ (σ g)⁻¹ v)

def cup (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (r : B) (b : X.decomp r → M) (η : G → Vd) (g h : X.decomp r) : A :=
  ev σ ρ χ g (η h) (b g)

def restrict₂ {T : Type} (X : Sites G P B) (r : B) (α : G → G → T)
    (g h : X.decomp r) := α g h

/-- A primitive for the global part of the cup product. -/
structure Primitive (X : Sites G P B) (S : Finset P) (σ : G →* Γ)
    (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ) (c : G → G → M) (η : G → Vd)
    (α : G → G → A) : Prop where
  lc : IsLocallyConstant (Function.uncurry α)
  support : Supported₂ X S α
  eq : ∀ g h k, (χ (σ g) : A) * α h k - α (g*h) k + α g (h*k) - α g h =
    ev σ ρ χ (g*h) (η k) (c g h)

abbrev Invariants (X : Sites G P B) (p : ℕ) :=
  ∀ r, (X.decomp r → X.decomp r → ZMod p) →ₗ[ZMod p] ZMod p

/-- Two ingredients from compact Poitou–Tate, and the degree-three
restriction isomorphism. The trace formula records our sign convention:
subtracting the compact boundary of α adds its local restriction. -/
structure CompactTrace (X : Sites G P B) (σ : G →* Γ)
    (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ) (inv : Invariants X p) (t : L → B) where
  finite : Finite (tests X σ ρ χ (places X t))
  pair : ∀ (c : G → G → M) (b : Locals X t M), Cone X σ ρ t c b →
    Module.Dual A (tests X σ ρ χ (places X t))
  primitive : ∀ c b, Cone X σ ρ t c b → ∀ η : tests X σ ρ χ (places X t),
    ∃ α, Primitive X (places X t) σ ρ χ c η.val α
  trace : ∀ c b (z : Cone X σ ρ t c b) (η : tests X σ ρ χ (places X t)) α,
    Primitive X (places X t) σ ρ χ c η.val α →
      pair c b z η = ∑ i, inv (t i) (restrict₂ X (t i) α + cup X σ ρ χ (t i) (b i) η.val)
  injective : ∀ c b (z : Cone X σ ρ t c b), (∀ η, pair c b z η = 0) → Exact X σ ρ t c b

end NewProof.Inertia
end
