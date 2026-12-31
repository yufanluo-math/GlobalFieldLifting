module

public import Mathlib

@[expose] public section


/-! Counting elements of full Frobenius period, without a density estimate. -/
noncomputable section
namespace GlobalProof.FF.Count
open Polynomial
open scoped Classical

variable {B : Type} [Field B]

def Full (ℓ n : ℕ) (x : B) : Prop :=
  x ^ (ℓ^n) = x ∧ ∀ d : ℕ, 0 < d → d < n → x ^ (ℓ^d) ≠ x

theorem fixedSet (B : Type) [Field B] {q : ℕ} (hq : 1 < q) :
    ∃ s : Finset B, s.card ≤ q ∧ ∀ x : B, x^q = x → x ∈ s := by
  let f : B[X] := X^q - X
  have hf : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero B hq
  refine ⟨f.roots.toFinset, ?_, fun x hx => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans (f.card_roots'.trans_eq
      (FiniteField.X_pow_card_sub_X_natDegree_eq B hq))
  · rw [Multiset.mem_toFinset, mem_roots hf]
    simp [IsRoot, f, hx]

private theorem smallPeriods (B : Type) [Field B] {ℓ : ℕ} (hℓ : 1 < ℓ) (n : ℕ) :
    ∃ s : Finset B, s.card ≤ ℓ^n ∧
      ∀ (x : B) (d : ℕ), 0 < d → d < n → x^(ℓ^d) = x → x ∈ s := by
  induction n with
  | zero => exact ⟨∅,by simp,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨s,hs,hm⟩ := ih
    by_cases hn : n = 0
    · subst n
      exact ⟨∅,by simp,fun _ _ hd hn => by omega⟩
    obtain ⟨t,ht,hu⟩ := fixedSet B (Nat.one_lt_pow hn hℓ)
    refine ⟨s ∪ t, (Finset.card_union_le _ _).trans ?_, ?_⟩
    · rw [pow_succ]
      nlinarith
    · intro x d hd he hx
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with h | rfl
      · exact Finset.mem_union_left _ (hm x d hd h hx)
      · exact Finset.mem_union_right _ (hu x hx)

theorem many_full (B : Type) [Field B] [IsAlgClosed B] (ℓ : ℕ)
    [Fact ℓ.Prime] [CharP B ℓ] (n r : ℕ) (h : r < n) :
    ∃ S : Finset B, ℓ^(n+r) ≤ S.card + ℓ^n ∧ ∀ x ∈ S, Full ℓ (n+r) x := by
  letI := ZMod.algebra B ℓ
  let F := GaloisField ℓ (n+r)
  have hn : n+r ≠ 0 := by omega
  have hF : Nat.card F = ℓ^(n+r) := GaloisField.card ℓ _ hn
  letI : Fintype F := Fintype.ofFinite _
  let i : F →ₐ[ZMod ℓ] B := IsAlgClosed.lift
  let s := Finset.univ.image i
  have hs : s.card = ℓ^(n+r) := by
    unfold s
    rw [Finset.card_image_of_injective _ (show Function.Injective i from i.injective), Finset.card_univ, ← Nat.card_eq_fintype_card, hF]
  obtain ⟨t,ht,hb⟩ := smallPeriods B (Fact.out : Nat.Prime ℓ).one_lt n
  refine ⟨s \ t,?_,?_⟩
  · have hl : s ⊆ (s \ t) ∪ t := by
      intro a ha
      by_cases e : a ∈ t <;> simp [ha,e]
    exact hs.ge.trans ((Finset.card_le_card hl).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ht _)))
  · intro x hx
    obtain ⟨hx,htx⟩ := Finset.mem_sdiff.mp hx
    have e : x ^ (ℓ^(n+r)) = x := by
      obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp hx
      rw [← map_pow, ← hF, Nat.card_eq_fintype_card, FiniteField.pow_card]
    refine ⟨e, fun d hd hd' he => htx ?_⟩
    by_cases hdn : d < n
    · exact hb x d hd hdn he
    apply hb x (n+r-d) (by omega) (by omega)
    have hpow : (x^(ℓ^d)) ^ (ℓ^(n+r-d)) = x^(ℓ^(n+r)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hd'.le]
    rw [he,e] at hpow
    exact hpow

theorem card_of_full {R : Type} [Field R] [Finite R] (ℓ : ℕ)
    [Fact ℓ.Prime] [CharP B ℓ] {n : ℕ} (hn : 0 < n)
    (i : R →+* B) {z : R} (hz : Full ℓ n (i z)) (hR : ∀ x, i x ^ (ℓ^n) = i x) :
    Nat.card R = ℓ^n := by
  haveI : CharP R ℓ := i.charP i.injective ℓ
  letI : Algebra (ZMod ℓ) R := ZMod.algebra R ℓ
  let d := Module.finrank (ZMod ℓ) R
  have hd : 0 < d := Module.finrank_pos
  have hcard : Nat.card R = ℓ^d := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod ℓ) (V:=R), Nat.card_zmod]
  apply le_antisymm
  · obtain ⟨s,hs,hm⟩ := fixedSet B (Nat.one_lt_pow hn.ne' (Fact.out : Nat.Prime ℓ).one_lt)
    let f : R → s := fun x => ⟨i x,hm _ (hR x)⟩
    have hinj : Function.Injective f := fun _ _ h => i.injective (congrArg Subtype.val h)
    simpa using (Nat.card_le_card_of_injective f hinj).trans (show Nat.card s ≤ ℓ^n by simpa)
  · rw [hcard]
    refine Nat.pow_le_pow_right (Fact.out : Nat.Prime ℓ).pos (le_of_not_gt fun h => ?_)
    letI : Fintype R := Fintype.ofFinite _
    exact hz.2 d hd h (by rw [← hcard, Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card])

#print axioms many_full
#print axioms card_of_full
end GlobalProof.FF.Count
end
