module

public import NewProof.BlocksCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The pairing used for every specialization is *one* bilinear map.
First prove additivity in the compact cycle directly from the trace,
then choose two linear retractions of subspaces. -/
noncomputable section
attribute [local instance 2000] Submodule.module
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable [DecidableEq P] {t : L → B} {q : I → B} {c : G → G → M}
  {b : Locals X t M} {n : Locals X q M} {inv : Invariants X p}
local notation "Old" => (tests X σ ρ χ (places X t))


variable {e : G → G → M} {b' : Locals X t M}


theorem CompactTrace.linear_left (T : CompactTrace X σ ρ χ inv t)
    (z : Cone X σ ρ t c b) (z' : Cone X σ ρ t e b') (η : Old) :
    T.pair _ _ (z.add z') η = T.pair _ _ z η + T.pair _ _ z' η := by
  obtain ⟨α,hα⟩ := T.primitive _ _ z η
  obtain ⟨β,hβ⟩ := T.primitive _ _ z' η
  rw [T.trace _ _ _ _ _ (hα.add hβ),T.trace _ _ _ _ _ hα,T.trace _ _ _ _ _ hβ,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have eq : restrict₂ X (t i) (α+β) = restrict₂ X (t i) α + restrict₂ X (t i) β := rfl
  have he : cup X σ ρ χ (t i) ((b+b') i) η.val =
      cup X σ ρ χ (t i) (b i) η.val + cup X σ ρ χ (t i) (b' i) η.val :=
    cup_add _ _ _ _
  rw [eq,he,← map_add]
  congr 1
  abel

structure BilinearForm (T : CompactTrace X σ ρ χ inv t) where
  form : Ambient X t M → (G → Vd) → A
  left : ∀ x y v, form (x+y) v = form x v + form y v
  right : ∀ x v w, form x (v+w) = form x v + form x w
  agrees : ∀ c b (z : Cone X σ ρ t c b) (η : Old), form (c,b) η.val = T.pair c b z η

theorem CompactTrace.extend [Fact p.Prime] (T : CompactTrace X σ ρ χ inv t) :
    Nonempty (BilinearForm T) := by
  let C := cycles X σ ρ t
  let D := tests X σ ρ χ (places X t)
  obtain ⟨P₁,h₁⟩ := (LinearMap.id : C →ₗ[A] C).exists_extend
  obtain ⟨P₂,h₂⟩ := (LinearMap.id : D →ₗ[A] D).exists_extend
  have r₁ (x : C) : P₁ x.val = x := LinearMap.congr_fun h₁ x
  have r₂ (η : D) : P₂ η.val = η := LinearMap.congr_fun h₂ η
  let u (x : C) (η : D) := T.pair x.val.1 x.val.2 x.property η
  refine ⟨⟨fun x η => u (P₁ x) (P₂ η),?_,?_,?_⟩⟩
  · intro x y η
    rw [map_add]
    exact T.linear_left (P₁ x).property (P₁ y).property (P₂ η)
  · intro x η ξ
    rw [map_add]
    exact map_add _ _ _
  · intro c b z η
    have eq : P₁ (c,b) = ⟨(c,b),z⟩ := r₁ ⟨(c,b),z⟩
    rw [eq,r₂]

theorem BilinearForm.zero_left {T : CompactTrace X σ ρ χ inv t} (B₀ : BilinearForm T) (η) :
    B₀.form 0 η = 0 := by
  have h := B₀.left 0 0 η
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

#print axioms CompactTrace.extend
end NewProof.Inertia
end
