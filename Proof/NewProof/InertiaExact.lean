module

public import NewProof.InertiaTrace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The obstruction with the chosen signed inertia can be killed by
changing only the unramified components at the new primes. -/
noncomputable section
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
local notation "Big" => (tests X σ ρ χ (places X (Sum.elim t q)))

variable [Fact p.Prime] [Finite M]

theorem trace_increment (h : ∀ i, SplitCup.Facts X (q i) p p (inv (q i)))
    (sp : ∀ i, X.Split σ.ker (q i))
    (big : CompactTrace X σ ρ χ inv (Sum.elim t q))
    (z : Cone X σ ρ t c b) (ref : References X σ ρ c q n)
    (u v : I → M) (η : Big) :
    big.pair c _ (z.enlarge ref sp (localChange h u v)) η =
      big.pair c _ (z.enlarge ref sp (localChange h 0 v)) η + ∑ i, η.val (X.τ (q i)) (u i) := by
  obtain ⟨α,pr⟩ := big.primitive c _ (z.enlarge ref sp (localChange h 0 v)) η
  rw [big.trace _ _ _ _ α pr,big.trace _ _ _ _ α pr]
  change localSum X σ ρ χ inv _ (augment b n (localChange h u v)) α η.val =
    localSum X σ ρ χ inv _ (augment b n (localChange h 0 v)) α η.val + _
  rw [new_local_sum h sp,new_local_sum h sp]
  simp only [Pi.zero_apply,map_zero,sum_const_zero]
  abel

theorem exact_after_enlargement (h : ∀ i, SplitCup.Facts X (q i) p p (inv (q i)))
    (ram : InertiaFacts X p (places X t)) (out : X.Avoids q (places X t))
    (sp : ∀ i, X.Split σ.ker (q i)) (cd : ∀ i, UnramifiedInvariant X (q i) inv)
    (old : CompactTrace X σ ρ χ inv t) (big : CompactTrace X σ ρ χ inv (Sum.elim t q))
    (z : Cone X σ ρ t c b) (ref : References X σ ρ c q n)
    (v : I → M) (cancel : ∀ ξ, old.pair c b z ξ = ∑ i, ξ.val (X.φ (q i)) (v i)) :
    ∃ u : I → M, Exact X σ ρ (Sum.elim t q) c (augment b n (localChange h u v)) := by
  let : Finite (tests X σ ρ χ (places X (Sum.elim t q))) := big.finite
  let e := big.pair c _ (z.enlarge ref sp (localChange h 0 v))
  have vanish (η : Big) (he : ∃ ξ : Old, ξ.val = η.val) : e η = 0 := by
    obtain ⟨ξ,hξ⟩ := he
    rw [show e η = _ from trace_old h out sp cd old big z ref v ξ η hξ,cancel,sub_self]
  obtain ⟨u,hu⟩ := adjust_increment ram out sp e vanish
  refine ⟨u,big.injective c _ (z.enlarge ref sp (localChange h u v)) ?_⟩
  intro η
  exact (trace_increment h sp big z ref u v η).trans (hu η)

#print axioms exact_after_enlargement
end NewProof.Inertia
end
