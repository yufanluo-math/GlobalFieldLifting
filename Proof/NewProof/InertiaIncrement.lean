module
public import Mathlib.Data.Fintype.BigOperators

public import NewProof.InertiaDescent

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Unramified increments at the new primes kill exactly those functionals
on the enlarged test space which vanish on the old tests. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A

local notation "Y" => (tests X σ ρ χ S)

variable [DecidableEq P] {t : L → B} {q : I → B}

def increment (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) (q : I → B) (u : Multiplicative (I → M)) :
    Module.Dual A (tests X σ ρ χ S) :=
  ∑ i, atElement X σ ρ χ S (X.τ (q i)) (u.toAdd i)

omit [DecidableEq P] in
theorem inc_eval (q : I → B) (u : Multiplicative (I → M)) (η : Y) :
    increment X σ ρ χ S q u η = ∑ i, η.val (X.τ (q i)) (u.toAdd i) := by
  rw [increment,LinearMap.sum_apply]
  rfl

omit [DecidableEq P] in
theorem inc_one : increment X σ ρ χ S q 1 = 0 := by
  ext η
  simp [inc_eval]

omit [DecidableEq P] in
theorem inc_mul (u v : Multiplicative (I → M)) :
    increment X σ ρ χ S q (u*v) = increment X σ ρ χ S q u + increment X σ ρ χ S q v := by
  ext η
  simp [inc_eval,sum_add_distrib]

omit [DecidableEq P] in
theorem inc_orth (η : Y) (h : ∀ u, increment X σ ρ χ S q u η = 0) :
    ∀ i, η.val (X.τ (q i)) = 0 := by
  classical
  intro i
  apply LinearMap.ext
  intro v
  have hh := h (Multiplicative.ofAdd (fun j => if j = i then v else 0))
  rw [inc_eval,Fintype.sum_eq_single i] at hh
  · simpa using hh
  · intro j hj
    simp [hj]

theorem adjust_increment [Fact p.Prime] [Finite (tests X σ ρ χ (places X (Sum.elim t q)))]
    (ram : InertiaFacts X p (places X t)) (out : X.Avoids q (places X t))
    (sp : ∀ i, X.Split σ.ker (q i))
    (e : Module.Dual A (tests X σ ρ χ (places X (Sum.elim t q))))
    (old : ∀ η, (∃ ξ : tests X σ ρ χ (places X t), ξ.val = η.val) → e η = 0) :
    ∃ w : I → M, ∀ η, e η + ∑ i, η.val (X.τ (q i)) (w i) = 0 := by
  obtain ⟨u,hu⟩ := cancel_group (increment X σ ρ χ _ q) inc_one inc_mul e
    (fun η h => old η (tests_descent ram out sp η (inc_orth η h)))
  exact ⟨u.toAdd,fun η => (inc_eval q u η) ▸ hu η⟩

#print axioms adjust_increment
end NewProof.Inertia
end
