module

public import NewProof.InertiaCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The shortened compact obstruction tested against a scaled coboundary

Working on cocycles allows us to use the actual trace formula of §5.1
without any assumption on descent of that formula to a quotient module.
The proof gives both a global primitive and the local primitives of its
restrictions corrected by the local cup products.
-/
noncomputable section
namespace NewProof.Temporary
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {S : Finset P} [Fintype L] [DecidableEq P]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

/-- Vanishing on continuous scalar coboundaries, required only for old
primes. The action on the codomain of the primitive is the Tate twist. -/
def KillsBoundaries (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ)
    (inv : Invariants X p) (r : B) : Prop :=
  ∀ f : X.decomp r → A, IsLocallyConstant f →
    inv r (fun g h => (χ (σ g) : A) * f h - f (g*h) + f g) = 0

def Killed (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (f : M → M) (η : G → Vd) : Prop :=
  ∃ e : Vd, ∀ x v, η x (f v) = ev σ ρ χ x e v - e v

variable {t : L → B} {c c' : G → G → M} {b b' : Locals X t M} {f : M → M}
    {η : G → (M →ₗ[ZMod p] ZMod p)} {e : M →ₗ[ZMod p] ZMod p} {inv : Invariants X p}

omit [TopologicalSpace G] in
theorem eval_scaled (comm : ∀ g v, ρ (σ g) (f v) = f (ρ (σ g) v))
    (he : ∀ x v, η x (f v) = ev σ ρ χ x e v - e v) (x y : G) (v : M) :
    ev σ ρ χ x (η y) (f v) = ev σ ρ χ (x*y) e v - ev σ ρ χ x e v := by
  have h := comm x⁻¹ v
  rw [map_inv] at h
  rw [ev,h,he]
  simp only [ev,map_mul,mul_inv_rev,LinearEquiv.mul_apply,Units.val_mul,mul_sub,mul_assoc]

omit [TopologicalSpace G] in
theorem eval_translate (x y : G) (u : M) (e : Vd) :
    ev σ ρ χ (x*y) e (ρ (σ x) u) = (χ (σ x) : A) * ev σ ρ χ y e u := by
  simp only [ev,map_mul,mul_inv_rev,LinearEquiv.mul_apply,Units.val_mul,mul_assoc]
  have hx : ρ (σ x)⁻¹ (ρ (σ x) u) = u := by
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  rw [hx]

theorem primitive_scaled [IsTopologicalGroup G] (hσ : IsLocallyConstant (σ : G → Γ))
    (hs : X.Supported (places X t) σ) (z : Cone X σ ρ t c b)
    (hc : ∀ g h, c' g h = f (c g h)) (comm : ∀ g v, ρ (σ g) (f v) = f (ρ (σ g) v))
    (he : ∀ x v, η x (f v) = ev σ ρ χ x e v - e v) :
    Primitive X (places X t) σ ρ χ c' η (fun g h => ev σ ρ χ (g*h) e (c g h)) where
  lc := lc_pair (hσ.comp_continuous (continuous_mul : Continuous (fun x : G × G => x.1*x.2)))
    z.lc (fun γ v => (χ γ : A) * e (ρ γ⁻¹ v))
  support := by
    intro r hr a ha x y
    obtain ⟨h₁,h₂⟩ := z.support r hr a ha x y
    simp only [ev,h₁,h₂,map_mul,hs r hr a ha,mul_one,and_self]
  eq := by
    intro g h k
    rw [hc,eval_scaled comm he,← eval_translate g (h*k),mul_assoc]
    have h₁ := sub_eq_zero.mp (z.dc g h k)
    rw [← h₁]
    simp only [ev,map_add,map_sub,mul_add,mul_sub]

theorem local_scaled (z : Cone X σ ρ t c b)
    (hb : ∀ i g, b' i g = f (b i g)) (comm : ∀ g v, ρ (σ g) (f v) = f (ρ (σ g) v))
    (he : ∀ x v, η x (f v) = ev σ ρ χ x e v - e v) (i : L) :
    restrict₂ X (t i) (fun g h => ev σ ρ χ (g*h) e (c g h)) +
      cup X σ ρ χ (t i) (b' i) η =
    (fun g h : X.decomp (t i) => (χ (σ g) : A) * (-ev σ ρ χ h e (b i h)) -
      (-ev σ ρ χ (g*h) e (b i (g*h))) + (-ev σ ρ χ g e (b i g))) := by
  funext g h
  simp only [Pi.add_apply,restrict₂,cup,hb,eval_scaled comm he,mul_neg]
  rw [← eval_translate (g : G) h]
  have h₁ := neg_eq_iff_eq_neg.mpr (z.db i g h)
  rw [← h₁]
  simp only [ev,map_add,map_sub,map_neg,mul_add,mul_sub,mul_neg]
  abel

theorem pair_zero [IsTopologicalGroup G] (tr : CompactTrace X σ ρ χ inv t)
    (hσ : IsLocallyConstant (σ : G → Γ)) (hs : X.Supported (places X t) σ)
    (hinv : ∀ i, KillsBoundaries X σ χ inv (t i))
    (z : Cone X σ ρ t c b) (z' : Cone X σ ρ t c' b')
    (hc : ∀ g h, c' g h = f (c g h)) (hb : ∀ i g, b' i g = f (b i g))
    (comm : ∀ g v, ρ (σ g) (f v) = f (ρ (σ g) v))
    (ψ : tests X σ ρ χ (places X t)) (hψ : Killed σ ρ χ f ψ.val) :
    tr.pair c' b' z' ψ = 0 := by
  obtain ⟨e,he⟩ := hψ
  rw [tr.trace _ _ _ _ _ (primitive_scaled hσ hs z hc comm he)]
  apply Finset.sum_eq_zero
  intro i _
  rw [local_scaled z hb comm he i]
  exact hinv i (fun g => -ev σ ρ χ g e (b i g)) <|
    lc_pair (hσ.comp_continuous continuous_subtype_val) (z.local_lc i)
      (fun γ v => -((χ γ : A) * e (ρ γ⁻¹ v)))

#print axioms pair_zero
end NewProof.Temporary
end
