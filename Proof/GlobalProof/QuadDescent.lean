module

public import GlobalProof.QuadConjugates
public import GlobalProof.Frob

@[expose] public section


/-!
# Descent by an odd elementary symmetric function

All conjugates of b approximate the same nonzero value at a chosen
valuation. The d-th elementary symmetric function therefore approximates
the d-th power of that value times the binomial coefficient. In odd
characteristic an odd d can be chosen with nonzero binomial coefficient,
even when the orbit size vanishes in the residue field.
-/
noncomputable section
namespace GlobalProof.FF.Quad
open IsLocalRing
variable {L : Type} [Field L]

theorem odd_coefficient (h₂ : (2 : L) ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, Odd d ∧ (n.choose d : L) ≠ 0 := by
  by_contra! h
  have he : ((1 : L) + 1)^n = (-1 + 1)^n := by
    rw [add_pow,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    rcases Nat.even_or_odd i with he|ho
    · rw [he.neg_one_pow,one_pow]
    · rw [h i ho,mul_zero,mul_zero]
  rw [one_add_one_eq_two,neg_add_cancel,zero_pow hn.ne'] at he
  exact pow_ne_zero n h₂ he

def Reduces (w : ValuationSubring L) (x : L) (a : ResidueField w) : Prop :=
  ∃ b : w, (b : L) = x ∧ residue w b = a

namespace Reduces
variable {w : ValuationSubring L}

theorem of_near {x : L} (h : x - 1 ∈ w.nonunits) : Reduces w x 1 := by
  obtain ⟨hm,he⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp h
  let a : w := ⟨x-1,hm⟩
  have hr : residue w a = 0 := (residue_eq_zero_iff a).mpr he
  refine ⟨a + 1,?_,by rw [map_add,hr,map_one,zero_add]⟩
  exact sub_add_cancel x 1

theorem sum {J : Type} (s : Finset J) (f : J → L) (g : J → ResidueField w)
    (h : ∀ i ∈ s, Reduces w (f i) (g i)) :
    Reduces w (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert i s hi ih =>
    obtain ⟨x,hx,ex⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨y,hy,ey⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨x + y, by rw [Finset.sum_insert hi,← hx,← hy]; rfl,
      by rw [map_add,ex,ey,Finset.sum_insert hi]⟩

theorem prod {J : Type} (s : Finset J) (f : J → L)
    (h : ∀ i ∈ s, Reduces w (f i) 1) : Reduces w (∏ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | insert i s hi ih =>
    obtain ⟨x,hx,ex⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨y,hy,ey⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨x * y, by rw [Finset.prod_insert hi,← hx,← hy]; rfl,
      by rw [map_mul,ex,ey,one_mul]⟩

theorem normalize {x : L} {n : ℕ} (h : Reduces w x n) (hn : (n : ResidueField w) ≠ 0) :
    Reduces w (x / n) 1 := by
  obtain ⟨y,hy,he⟩ := h
  have hu : IsUnit (n : w) := (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast]; exact hn)
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  refine ⟨y * u,?_,?_⟩
  · have hn' : (n : L) * (u : L) = 1 := by
      have h := congrArg w.subtype hu
      rw [map_mul,map_natCast,map_one] at h
      exact h
    change (y : L) * (u : L) = _
    rw [hy,div_eq_mul_inv,inv_eq_of_mul_eq_one_right hn']
  · have h := congrArg (residue w) hu
    rw [map_mul,map_natCast,map_one] at h
    rw [map_mul,he,h]

end Reduces

def elementary (A : Finset L) (d : ℕ) : L :=
  ∑ T ∈ A.powersetCard d, ∏ a ∈ T, a

theorem elementary_near (A : Finset L) (d : ℕ) (w : ValuationSubring L) (x : L)
    (ha : ∀ a ∈ A, a / x - 1 ∈ w.nonunits) :
    Reduces w (elementary A d / x^d) (A.card.choose d) := by
  have h := Reduces.sum (A.powersetCard d) (fun T => (∏ a ∈ T, a) / x^d)
    (fun _ => (1 : ResidueField w)) (by
      intro T hT
      obtain ⟨hs,hcard⟩ := Finset.mem_powersetCard.mp hT
      have ht := Reduces.prod T (fun a => a/x) (w:=w) (fun a h => Reduces.of_near (ha a (hs h)))
      rw [Finset.prod_div_distrib,Finset.prod_const,hcard] at ht
      exact ht)
  rw [← Finset.sum_div,Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,mul_one] at h
  exact h

variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K

private theorem elementary_fixed (A : Finset Ω) (d : ℕ) (g : Γ)
    (ha : A.map g.toEquiv.toEmbedding = A) : g (elementary A d) = elementary A d := by
  have h : elementary (A.map g.toEquiv.toEmbedding) d = elementary A d := congrArg (fun B => elementary B d) ha
  apply Eq.trans _ h
  unfold elementary
  rw [map_sum,Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro T _
  change g (∏ a ∈ T, a) = ∏ a ∈ T.map g.toEquiv.toEmbedding, a
  rw [map_prod,Finset.prod_map]
  rfl

#print axioms odd_coefficient
#print axioms elementary_near
theorem residue_card (h : ringChar K ≠ 0) (w : ValuationSubring Ω) {n : ℕ} (hn : (n : K) ≠ 0) :
    (n : ResidueField w) ≠ 0 := by
  let : CharP Ω (ringChar K) := charP_of_injective_ringHom
    (f:=algebraMap K Ω) (algebraMap K Ω).injective _
  let : CharP w (ringChar K) := w.subtype.charP w.subtype_injective _
  have hp := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h
  have he : ringChar (ResidueField w) = ringChar K := by
    apply CharP.ringChar_of_prime_eq_zero hp
    rw [← map_natCast (residue w),CharP.cast_eq_zero,map_zero]
  intro e
  apply hn
  rw [CharP.cast_eq_zero_iff K (ringChar K)]
  rw [CharP.cast_eq_zero_iff (ResidueField w) (ringChar (ResidueField w)),he] at e
  exact e

theorem descend (c : Cross K 2) (S : Finset (FinPrime K)) (t : S → Ω) (b : Ω)
    (hb : ∀ (v : S) (g : Γ), g b / t v - 1 ∈ (base v.val).w.nonunits) :
    ∃ (a : Ω) (d : ℕ), Odd d ∧ (∀ g : Γ, g a = a) ∧
      ∀ v : S, Reduces (base v.val).w (a / (t v)^d) 1 := by
  let : CompactSpace Γ := ag_compact K
  have hfin : (Set.range fun g : Γ => g b).Finite :=
    (⟨_,gal_eval_lc K b⟩ : LocallyConstant Γ Ω).range_finite
  let A := hfin.toFinset
  have ha (x : Ω) : x ∈ A ↔ ∃ g : Γ, g b = x := hfin.mem_toFinset
  have hg (g : Γ) : A.map g.toEquiv.toEmbedding = A := by
    ext x
    rw [Finset.mem_map,ha]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨f,rfl⟩ := (ha z).mp hz
      exact ⟨g * f,rfl⟩
    · rintro ⟨f,rfl⟩
      exact ⟨g.symm (f b),(ha _).mpr ⟨g⁻¹ * f,rfl⟩,g.apply_symm_apply _⟩
  have h₂ : (2:K) ≠ 0 := by
    intro he
    apply c.ne
    apply CharP.ringChar_of_prime_eq_zero Nat.prime_two
    simpa using he
  obtain ⟨d,hd,hn⟩ := odd_coefficient h₂ A.card
    (Finset.card_pos.mpr ⟨b,(ha b).mpr ⟨1,rfl⟩⟩)
  refine ⟨elementary A d / A.card.choose d,d,hd,?_,?_⟩
  · intro g
    rw [map_div₀,elementary_fixed A d g (hg g),map_natCast]
  · intro v
    rw [div_right_comm]
    apply Reduces.normalize _ (residue_card c.pos (base v.val).w hn)
    refine elementary_near A d _ _ ?_
    intro z hz
    obtain ⟨g,rfl⟩ := (ha z).mp hz
    exact hb v g

#print axioms descend

end GlobalProof.FF.Quad
end
