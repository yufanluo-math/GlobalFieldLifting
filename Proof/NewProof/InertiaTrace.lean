module

public import NewProof.InertiaAugment

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Trace under enlargement with a prescribed vector v and a free
unramified increment u. We keep the primitive in the formula so
that both support and changes of target can be compared. -/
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


def localSum (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (inv : Invariants X p) (t : L → B) (b : Locals X t M) (α : G → G → A) (η : G → Vd) :=
  ∑ i, inv (t i) (restrict₂ X (t i) α + cup X σ ρ χ (t i) (b i) η)

variable [Fact p.Prime] [Finite M]

def localChange (h : ∀ i, SplitCup.Facts X (q i) p p (inv (q i))) (u v : I → M)
    (i : I) := SplitCup.make (h i).coord (u i) (v i)

theorem new_local_sum (h : ∀ i, SplitCup.Facts X (q i) p p (inv (q i)))
    (sp : ∀ i, X.Split σ.ker (q i)) (u v : I → M)
    (α : G → G → A) (η : Big) :
    localSum X σ ρ χ inv (Sum.elim t q) (augment b n (localChange h u v)) α η.val =
      localSum X σ ρ χ inv t b α η.val + localSum X σ ρ χ inv q n α η.val +
      ((∑ i, η.val (X.τ (q i)) (u i)) - ∑ i, η.val (X.φ (q i)) (v i)) := by
  unfold localSum
  rw [Fintype.sum_sum_type,add_assoc,← sum_sub_distrib,← sum_add_distrib]
  apply congrArg (fun a => (∑ j, inv (t j) (restrict₂ X (t j) α +
    cup X σ ρ χ (t j) (b j) η.val)) + a)
  apply sum_congr rfl
  intro i _
  let a := localChange h u v i
  change inv (q i) (restrict₂ X (q i) α +
    cup X σ ρ χ (q i) (fun x => n i x + a.val x) η.val) = _
  rw [cup_add,← add_assoc,map_add,SplitCup.cup (h i) (sp i) η a (.inl rfl)]
  simp only [a,localChange,SplitCup.at_frob,SplitCup.at_inertia]

theorem trace_old (h : ∀ i, SplitCup.Facts X (q i) p p (inv (q i)))
    (out : X.Avoids q (places X t)) (sp : ∀ i, X.Split σ.ker (q i))
    (cd : ∀ i, UnramifiedInvariant X (q i) inv)
    (old : CompactTrace X σ ρ χ inv t) (big : CompactTrace X σ ρ χ inv (Sum.elim t q))
    (z : Cone X σ ρ t c b) (ref : References X σ ρ c q n) (v : I → M)
    (ξ : Old) (η : Big) (same : ξ.val = η.val) :
    big.pair c _ (z.enlarge ref sp (localChange h 0 v)) η =
      old.pair c b z ξ - ∑ i, ξ.val (X.φ (q i)) (v i) := by
  obtain ⟨α,pr⟩ := old.primitive c b z ξ
  have p' := pr.enlarge q
  rw [same] at p'
  have nr : localSum X σ ρ χ inv q n α ξ.val = 0 :=
    sum_eq_zero (fun i _ => new_invariant_zero (sp i) (out i) ξ pr (ref.err i) (ref.lc i)
      (ref.un i) (cd i))
  rw [big.trace _ _ _ _ α p',old.trace _ _ _ _ α pr]
  change localSum X σ ρ χ inv _ _ α η.val = localSum X σ ρ χ inv t b α ξ.val - _
  rw [new_local_sum h sp,← same,nr,add_zero]
  simp [sub_eq_add_neg]

#print axioms new_local_sum
#print axioms trace_old
end NewProof.Inertia
end
