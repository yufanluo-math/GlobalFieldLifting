module

public import Unconditional.GlobalCochainRepresentatives
public import Unconditional.GlobalCochainRamification

@[expose] public section


/-!
# Counting primitives by their values on tame inertia

For every collection of primitives with different pairs (class,
cochain), each possible tuple of values accounts for at most |H¹|
members of the collection. No prior finiteness of H² is needed.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

theorem fiber_count {α β γ G B X : Type} [AddCommGroup B] [Finite β] [Finite γ]
    (v : α → β) (x : α → X) (f : α → G → B) (ev : G → γ → B)
    (sep : ∀ a b, x a = x b → f a = f b → a = b)
    (h : ∀ a b, v a = v b → x a = x b ∧ ∃ y : γ, ∀ g, ev g y = f a g - f b g) :
    Nat.card α ≤ Nat.card β * Nat.card γ := by
  let s : Set.range v → α := fun b => b.property.choose
  let s' : α → α := fun a => s ⟨v a,a,rfl⟩
  have hs (a : α) : v a = v (s' a) :=
    (show v (s ⟨v a,a,rfl⟩) = v a from
      (show v a ∈ Set.range v from ⟨a,rfl⟩).choose_spec).symm
  choose t ht using fun a => (h a (s' a) (hs a)).2
  let r (a : α) := (v a,t a)
  have inj : Function.Injective r := by
    intro a b hab
    have hv : v a = v b := congrArg Prod.fst hab
    have he : t a = t b := congrArg Prod.snd hab
    have hr : s' a = s' b := congrArg s (Subtype.ext hv)
    apply sep a b (h a b hv).1
    funext g
    have eq := ht a g
    rw [hr,he,ht] at eq
    exact sub_left_inj.mp eq.symm
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective r inj

variable {K : Type} [Field K] {R : Type} [CommRing R]
  {p : ℕ} [Fact p.Prime] (M : Frame K) (c : Cross K p)
  {S T : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)
variable (A : Action R ((places K).group S)) (tr : ∀ g m, A.act g m = m)
    (e : A.M ≃+ ZMod p)

include M c tr e in
theorem primitive_bound [Finite A.H1] {α : Type} (x : α → A.H2)
    (f : α → Γ → A.M) (lc : ∀ a, IsLocallyConstant (f a))
    (hf : ∀ a, Realizes A (x a) (f a)) (q : ∀ a, ∀ v ∉ T, Quiet (f a) v)
    (sep : ∀ a b, x a = x b → f a = f b → a = b) :
    Nat.card α ≤ p^(T \ S).card * Nat.card A.H1 := by
  let v (a : α) (w : ↥(T \ S)) := e (valueAt M (f a) w.val)
  let ev (g : Γ) (y : A.H1) := A.eval ((places K).proj S g) (tr _) y
  have hb : Nat.card (↥(T \ S) → ZMod p) = p^(T \ S).card := by
    rw [Nat.card_fun,Nat.card_zmod]
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [← hb]
  apply fiber_count v x f ev sep
  intro a b hab
  apply Realizes.difference tr (hf a) (hf b)
  apply descend_difference M c e (hf a).primitive (hf b).primitive (lc a) (lc b) (q a) (q b)
  exact fun w hw => e.injective (congrFun hab ⟨w,hw⟩)

#print axioms primitive_bound
end GlobalProof.FF.Kummer
end
