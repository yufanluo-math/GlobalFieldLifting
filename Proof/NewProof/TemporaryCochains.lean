module

public import NewProof.TemporaryPairing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar cochains for the compact support trace

Restriction of a supported cochain on the absolute group means the
restriction of a cochain on the quotient unramified away from S.
All cochains are continuous for the discrete topology on coefficients.
The scalar character acts on the left.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  {S : Finset P} [Fintype L] [DecidableEq P]
local notation "A" => ZMod m

/-- Reciprocity for scalar two-cocycles with the indicated support. -/
def Reciprocity (X : Sites G P B) (Sa : Finset P) (ε : G →* Aˣ) (inv : Invariants X m) : Prop :=
  ∀ (L : Type) [Fintype L] (t : L → B), X.Distinct t → Sa ⊆ places X t →
    ∀ c : G → G → A, IsLocallyConstant (Function.uncurry c) → Supported₂ X (places X t) c →
      (∀ x y z, (ε x).val * c y z - c (x*y) z + c x (y*z) - c x y = 0) →
        ∑ i, inv (t i) (restrict₂ X (t i) c) = 0

abbrev Scalar₃ (G : Type) (m : ℕ) := G → G → G → ZMod m

abbrev Local₂ (X : Sites G P B) (t : L → B) (m : ℕ) :=
  ∀ i, X.decomp (t i) → X.decomp (t i) → ZMod m

def Continuous₃ (c : Scalar₃ G m) : Prop :=
  IsLocallyConstant (fun x : G × G × G => c x.1 x.2.1 x.2.2)

def Supported₃ (X : Sites G P B) (S : Finset P) (c : Scalar₃ G m) : Prop :=
  ∀ r, X.prime r ∉ S → ∀ a ∈ X.inertia r, ∀ x y z,
    c (x*a) y z = c x y z ∧ c x (y*a) z = c x y z ∧ c x y (z*a) = c x y z

def Closed₃ (ε : G →* Aˣ) (c : Scalar₃ G m) : Prop :=
  ∀ w x y z, (ε w).val * c x y z - c (w*x) y z + c w (x*y) z - c w x (y*z) + c w x y = 0

structure Fills (X : Sites G P B) (S : Finset P) (ε : G →* Aˣ)
    (c : Scalar₃ G m) (a : G → G → A) : Prop where
  lc : IsLocallyConstant (Function.uncurry a)
  support : Supported₂ X S a
  eq : ∀ x y z, (ε x).val * a y z - a (x*y) z + a x (y*z) - a x y = c x y z

/-- The kernel of scalar H³ localization is zero. A local primitive is
written with the cone sign. In positive degrees the usual local complex
computes Tate cohomology also at the real places. -/
def ThirdInjection (X : Sites G P B) (ε : G →* Aˣ) (t : L → B) : Prop :=
  ∀ c : Scalar₃ G m, Continuous₃ c → Supported₃ X (places X t) c → Closed₃ ε c →
    (∀ i, ∃ b : X.decomp (t i) → X.decomp (t i) → A, IsLocallyConstant (Function.uncurry b) ∧
      ∀ x y z : X.decomp (t i),
        (ε x).val * b y z - b (x*y) z + b x (y*z) - b x y = -c x y z) →
    ∃ a, Fills X (places X t) ε c a

/-- Degree three of the mapping cone with differential (d,-res-d). -/
structure Cone₃ (X : Sites G P B) (ε : G →* Aˣ) (t : L → B)
    (c : Scalar₃ G m) (b : Local₂ X t m) : Prop where
  lc : Continuous₃ c
  support : Supported₃ X (places X t) c
  dc : Closed₃ ε c
  local_lc : ∀ i, IsLocallyConstant (Function.uncurry (b i))
  db : ∀ i, ∀ x y z : X.decomp (t i),
    (ε x).val * b i y z - b i (x*y) z + b i x (y*z) - b i x y = -c x y z

def Exact₃ (X : Sites G P B) (ε : G →* Aˣ) (t : L → B)
    (c : Scalar₃ G m) (b : Local₂ X t m) : Prop :=
  ∃ (a : G → G → A) (u : Locals X t A), Fills X (places X t) ε c a ∧
    (∀ i, IsLocallyConstant (u i)) ∧ ∀ i, ∀ x y : X.decomp (t i),
      b i x y = -a x y - ((ε x).val * u i y - u i (x*y) + u i x)

theorem Cone₃.fills {ε : G →* Aˣ} {t : L → B} {c : Scalar₃ G m} {b : Local₂ X t m}
    (z : Cone₃ X ε t c b) (inj : ThirdInjection X ε t) :
    ∃ a, Fills X (places X t) ε c a :=
  inj c z.lc z.support z.dc (fun i => ⟨b i,z.local_lc i,z.db i⟩)

#print axioms Cone₃.fills
end NewProof.Temporary.PT
end
