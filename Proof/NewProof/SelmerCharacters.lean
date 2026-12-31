module

public import NewProof.SelmerPT
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Counting additive characters without invoking Pontryagin duality

For the local length drop we only need an upper bound on the number
of possible characters. The proof separates one cyclic factor at a time.
-/

noncomputable section
namespace NewProof.Selmer

private lemma char_code {X : Type} [AddCommGroup X] [Finite X] (x : X) :
    ∃ key : (X →+ RationalCircle) → Fin (addOrderOf x), ∀ f g, key f = key g → f x = g x := by
  let m := addOrderOf x
  have pos : 0 < m := addOrderOf_pos _
  have h (f : X →+ RationalCircle) :
      ∃ i : Fin m, (((i.val : ℚ) / m * 1 : ℚ) : RationalCircle) = f x := by
    have hz : m • f x = 0 := by
      rw [← map_nsmul,show m • x = 0 from addOrderOf_nsmul_eq_zero x,map_zero]
    obtain ⟨i,hi,eq⟩ := (AddCircle.nsmul_eq_zero_iff pos).mp hz
    exact ⟨⟨i,hi⟩,eq⟩
  choose key hkey using h
  refine ⟨key,fun f g he => ?_⟩
  rw [← hkey f,← hkey g,he]

/-- Code all characters by elements of the group. No decomposition
into invariant factors is needed. -/
theorem char_embedding (X : Type) [AddCommGroup X] [Finite X] :
    Nonempty ((X →+ RationalCircle) ↪ X) := by
  classical
  cases subsingleton_or_nontrivial X with
  | inl h =>
    refine ⟨⟨fun _ => 0, fun f g _ => ?_⟩⟩
    ext x
    rw [h.elim x 0,map_zero,map_zero]
  | inr h =>
    obtain ⟨x,hx⟩ := exists_ne (0 : X)
    let N := AddSubgroup.zmultiples x
    let m := addOrderOf x
    have size : Nat.card X = Nat.card (X ⧸ N) * m := by
      rw [N.card_eq_card_quotient_mul_card_addSubgroup]
      rw [show Nat.card N = m from Nat.card_zmultiples x]
    have lt : Nat.card (X ⧸ N) < Nat.card X := by
      have hm : 1 < m := by
        have pos : 0 < m := addOrderOf_pos _
        have ne : m ≠ 1 := fun e => hx (AddMonoid.addOrderOf_eq_one_iff.mp e)
        omega
      rw [size]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hm (Nat.card_pos (α := X ⧸ N))
    obtain ⟨embed⟩ := char_embedding (X ⧸ N)
    obtain ⟨key,hkey⟩ := char_code x
    let rep (i : Fin m) : X →+ RationalCircle :=
      if h : ∃ f, key f = i then Classical.choose h else 0
    have rep_key (f : X →+ RationalCircle) : key (rep (key f)) = key f := by
      have h : ∃ g, key g = key f := ⟨f,rfl⟩
      unfold rep
      rw [dif_pos h]
      exact Classical.choose_spec h
    have zero (f : X →+ RationalCircle) :
        N ≤ (f - rep (key f)).ker := by
      intro y hy
      obtain ⟨a,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
      change (f - rep (key f)) (a • x) = 0
      rw [map_zsmul,AddMonoidHom.sub_apply,hkey _ _ (rep_key f),sub_self,smul_zero]
    let rest (f : X →+ RationalCircle) :=
      QuotientAddGroup.lift N (f - rep (key f)) (zero f)
    have eq : Nat.card ((X ⧸ N) × Fin m) = Nat.card X := by
      rw [Nat.card_prod,Nat.card_fin,← size]
    obtain ⟨e⟩ := Finite.card_eq.mp eq
    refine ⟨⟨fun f => e (embed (rest f),key f),?_⟩⟩
    intro f g he
    have pair := e.injective he
    have hrest := embed.injective (congrArg Prod.fst pair)
    have hkey' : key f = key g := congrArg Prod.snd pair
    ext y
    have hv : (f - rep (key f)) y = (g - rep (key g)) y :=
      DFunLike.congr_fun hrest (QuotientAddGroup.mk y)
    rw [hkey',AddMonoidHom.sub_apply,AddMonoidHom.sub_apply] at hv
    exact sub_left_inj.mp hv
termination_by Nat.card X

/-- A nondegenerate pairing with the additive characters of a finite
group automatically represents every such character. -/
theorem character_perfect {X : Type} [AddCommGroup X] [Finite X]
    (pair : X →+ (X →+ RationalCircle)) (inj : Function.Injective pair) :
    Function.Bijective pair := by
  obtain ⟨e⟩ := char_embedding X
  have surj : Function.Surjective (e ∘ pair) := Finite.surjective_of_injective (e.injective.comp inj)
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨x,hx⟩ := surj (e y)
  exact ⟨x,e.injective hx⟩

#print axioms char_embedding
#print axioms character_perfect
end NewProof.Selmer
