module

public import NewProof.MovingLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Inertia at different prolongations is conjugate. At primes outside S
the image of a tame generator detects a continuous image of inertia
of p-power exponent. No hypothesis is made on a decomposition image. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  {S : Finset P} [Fintype I]
local notation "A" => ZMod m
local notation "U" => Row Γ A


structure InertiaFacts (X : Sites G P B) (p : ℕ) (S : Finset P) : Prop where
  conj : ∀ r t, X.prime t = X.prime r → ∀ g ∈ X.inertia t,
    ∃ x h, h ∈ X.inertia r ∧ g = x*h*x⁻¹
  generator : ∀ r, X.prime r ∉ S → ∀ (H : Type) [Group H] (f : G → H),
    IsLocallyConstant f → (∀ a ∈ X.inertia r, ∀ b ∈ X.inertia r, f (a*b) = f a * f b) →
    ∀ k : ℕ, (∀ a ∈ X.inertia r, f a ^ (p^k) = 1) → f (X.τ r) = 1 →
    ∀ a ∈ X.inertia r, f a = 1

theorem InertiaFacts.kill {r : B} (ram : InertiaFacts X p S) (hr : X.prime r ∉ S)
    (split : X.Split σ.ker r) {d : G → U} (hd : Crossed σ d) (k : ℕ)
    (hm : m = p ^ k) (hτ : d (X.τ r) = 0) :
    ∀ t, X.prime t = X.prime r → ∀ g ∈ X.inertia t, d g = 0 := by
  have trivial (a : G) (ha : a ∈ X.inertia r) : σ a = 1 := split (X.ile r ha)
  have hl : IsLocallyConstant (fun g => Multiplicative.ofAdd (d g)) :=
    lc_pair hd.lc hd.lc (fun x _ => Multiplicative.ofAdd x)
  have hom : ∀ a ∈ X.inertia r, ∀ b ∈ X.inertia r,
      Multiplicative.ofAdd (d (a*b)) = Multiplicative.ofAdd (d a) * Multiplicative.ofAdd (d b) :=
    fun a ha b hb => congrArg Multiplicative.ofAdd (hd.onKernel a b (trivial a ha) (trivial b hb))
  have exp : ∀ a ∈ X.inertia r, Multiplicative.ofAdd (d a) ^ (p^k) = 1 := by
    intro a _
    rw [← hm, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul A, ZMod.natCast_self,zero_smul]
    rfl
  have un := ram.generator r hr _ _ hl hom k exp (by rw [hτ]; rfl)
  intro t ht g hg
  obtain ⟨x,h,hh,rfl⟩ := ram.conj r t ht g hg
  have zero : d h = 0 := Multiplicative.ofAdd.injective (un h hh)
  rw [hd.conjugate _ _ (trivial h hh), zero, map_zero]

theorem InertiaFacts.kill_hom {r : B} (ram : InertiaFacts X p S) (hr : X.prime r ∉ S)
    {F : G →* E} (hd : IsLocallyConstant (F : G → E)) (k : ℕ)
    (ht : ∀ g ∈ X.inertia r, F g ^ (p^k) = 1) (hτ : F (X.τ r) = 1) :
    ∀ t, X.prime t = X.prime r → ∀ g ∈ X.inertia t, F g = 1 := by
  have un := ram.generator r hr _ _ hd (fun x _ y _ => map_mul F x y) k ht hτ
  intro t h g hg
  obtain ⟨x,u,hu,rfl⟩ := ram.conj r t h g hg
  rw [map_mul,map_mul,un u hu,mul_one,map_inv,mul_inv_cancel]

#print axioms InertiaFacts.kill
#print axioms InertiaFacts.kill_hom
end NewProof.Moving
end
