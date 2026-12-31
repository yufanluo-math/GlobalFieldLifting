module

public import NewProof.TruncGL
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Constructing the coefficient field without choosing Witt coordinates.
Raising to qʰ kills the augmentation ideal and induces the identity on
the quotient field. This also proves uniqueness of the section. -/
noncomputable section
namespace NewProof.Coefficient
open Matrix NewProof.Graded
variable {R k : Type} [CommRing R] [Field k] [Finite k] {p h : ℕ} [Fact p.Prime] [CharP k p]


omit [Fact p.Prime] [Finite k] in
theorem characteristic (q : R →+* k) (hp : (p:R) = 0) : CharP R p where
  cast_eq_zero_iff n := by
    constructor
    · intro hn
      have e := congrArg q hn
      rw [map_natCast,map_zero] at e
      exact (CharP.cast_eq_zero_iff k p n).mp e
    · rintro ⟨t,rfl⟩
      rw [Nat.cast_mul,hp,zero_mul]

include p in
theorem coefficient (q : R →+* k) (surj : Function.Surjective q)
    (hp : (p:R) = 0) (nil : RingHom.ker q ^ h = ⊥) :
    ∃! s : k →+* R, ∀ x, q (s x) = x := by
  let : CharP R p := characteristic q hp
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨n,_,en⟩ := FiniteField.card k p
  let f := iterateFrobenius R p (n.val * h)
  have ef (x : R) : f x = x ^ (Fintype.card k ^ h) := by
    rw [en,← pow_mul,iterateFrobenius_def]
  have incl : RingHom.ker q ≤ RingHom.ker f := by
    intro x hx
    rw [RingHom.mem_ker,ef]
    have big : h ≤ Fintype.card k ^ h :=
      (Nat.lt_pow_self (Fintype.one_lt_card (α := k))).le
    have hm := Ideal.pow_le_pow_right big (Ideal.pow_mem_pow hx (Fintype.card k ^ h))
    rwa [nil,Ideal.mem_bot] at hm
  obtain ⟨v,ev⟩ := surj.hasRightInverse
  let s := q.liftOfRightInverse v ev ⟨f,incl⟩
  have es (x : R) : s (q x) = x ^ (Fintype.card k ^ h) := by
    exact (DFunLike.congr_fun (q.liftOfRightInverse_comp v ev ⟨f,incl⟩) x).trans (ef x)
  refine ⟨s,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := surj y
    rw [es,map_pow,FiniteField.pow_card_pow]
  · intro t ht
    ext a
    have e := es (t a)
    rw [ht,← map_pow,FiniteField.pow_card_pow] at e
    exact e.symm

open IsLocalRing
variable [IsLocalRing R] [Finite (ResidueField R)] [CharP (ResidueField R) p]

theorem at_height (hh : 1 ≤ h) (hp : (p:R) ∈ maximalIdeal R ^ h) :
    ∃! s : ResidueField R →+* trunc (maximalIdeal R) h,
      ∀ x, res (maximalIdeal R) hh (s x) = x := by
  let I := maximalIdeal R
  have zero : (p : trunc I h) = 0 := by
    rw [← map_natCast (proj I h)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have nil : RingHom.ker (res I hh) ^ h = ⊥ := by
    rw [layer_kernel,layerIdeal,← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  exact coefficient (k := ResidueField R) (res I hh) (Ideal.Quotient.factor_surjective _)
    zero nil

#print axioms coefficient
#print axioms at_height
end NewProof.Coefficient
end
