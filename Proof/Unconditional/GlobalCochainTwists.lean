module

public import Unconditional.GlobalCochainCount
public import Unconditional.GlobalKummerInertia
public import Unconditional.GlobalSamples

@[expose] public section


/-!
# Twisting primitives by Kummer characters

Twisting by characters of units on T contributes a factor p^|T| on
the left. The possible values on inertia outside S contribute only
p^(|T| - |S|) on the right.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer GroundTheory.FunctionField
open scoped Classical
set_option maxHeartbeats 1650000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {K : Type} [Field K] {R : Type} [CommRing R]
  {p : ℕ} [Fact p.Prime] (M : Frame K) (c : Cross K p)
  {ζ : K} (hz : IsPrimitiveRoot ζ p)
  (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K] [Finite (Pic0 k K)]
  {S T : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)
variable (A : Action R ((places K).group S)) (tr : ∀ g m, A.act g m = m)
    (e : A.M ≃+ ZMod p)

include M c hz k tr e in
theorem twist_count [Finite A.H1] {α : Type} [Finite α] (x : α → A.H2)
    (inj : Function.Injective x) (f : α → Γ → A.M) (lc : ∀ a, IsLocallyConstant (f a))
    (hf : ∀ a, Realizes A (x a) (f a)) (q : ∀ a, ∀ v ∉ T, Quiet (f a) v)
    (ns : S.Nonempty) (st : S ⊆ T) :
    Nat.card α * p^S.card ≤ Nat.card A.H1 := by
  obtain ⟨J,fJ,u,nj,sup,inj'⟩ := samples hz k T (ns.mono st)
  let t (j : J) (g : Γ) := e.symm (character hz (u j) g)
  have add (j : J) (g h : Γ) : t j (g*h) = t j g + t j h := by
    unfold t
    rw [character_mul,map_add]
  let F (a : α × J) (g : Γ) := f a.1 g + t a.2 g
  have lc' (a : α × J) : IsLocallyConstant (F a) :=
    (lc a.1).add ((character_lc hz (u a.2)).comp e.symm)
  have hf' (a : α × J) : Realizes A (x a.1) (F a) := (hf a.1).add_hom (add a.2)
  have q' (a : α × J) (v : FinPrime K) (hv : v ∉ T) : Quiet (F a) v := by
    intro g hg
    have one : t a.2 1 = 0 := by
      have h := add a.2 1 1
      rw [one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    unfold F
    rw [q a.1 v hv g hg,one]
    unfold t
    rw [unramified k hz c (sup a.2) (base v) hv g hg,map_zero]
  have sep (a b : α × J) (he : x a.1 = x b.1) (h : F a = F b) : a = b := by
    have eq := inj he
    apply Prod.ext eq
    apply inj'
    funext g
    have h' := congrFun h g
    unfold F at h'
    rw [eq] at h'
    exact e.symm.injective (add_left_cancel h')
  have hb := primitive_bound M c A tr e (fun a : α × J => x a.1) F lc' hf' q' sep
  rw [Nat.card_prod,nj] at hb
  have hc : T.card = S.card + (T \ S).card := by
    rw [add_comm,Finset.card_sdiff_add_card_eq_card st]
  rw [hc,pow_add,← mul_assoc,mul_comm (p^_)] at hb
  exact Nat.le_of_mul_le_mul_right hb (pow_pos (Fact.out : p.Prime).pos _)

#print axioms twist_count
end GlobalProof.FF.Kummer
end
