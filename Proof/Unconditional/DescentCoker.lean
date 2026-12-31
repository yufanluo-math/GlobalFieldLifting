module

public import Unconditional.GlobalEuler
public import Unconditional.GlobalChar

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open NewProof.Selmer.Standard.Compact
variable {X X' Y Y' Z Z' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup Y]
    [AddCommGroup Y'] [AddCommGroup Z] [AddCommGroup Z']
    (a : X →+ X') (b : Y →+ Y') (c : Z →+ Z')
    (i : X →+ Y) (r : Y →+ Z) (u : X' →+ Y') (v : Y' →+ Z')
    (h : ∀ x, u (a x) = b (i x)) (k : ∀ y, v (b y) = c (r y))

abbrev Coker (a : X →+ X') := X' ⧸ a.range

def mapC (a : X →+ X') (b : Y →+ Y') (i : X →+ Y) (u : X' →+ Y')
    (h : ∀ x, u (a x) = b (i x)) : Coker a →+ Coker b :=
  QuotientAddGroup.lift a.range ((QuotientAddGroup.mk' b.range).comp u) (by
    rintro _ ⟨x,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff (u (a x))).mpr ⟨i x,(h x).symm⟩)

theorem coker_bound [Finite X'] [Finite Z'] (h : ∀ x, u (a x) = b (i x))
    (k : ∀ y, v (b y) = c (r y)) (onto : Function.Surjective r)
    (ex : Function.Exact u v) :
    Nat.card (Coker b) ≤ Nat.card (Coker a) * Nat.card (Coker c) := by
  let I := mapC a b i u h
  let R := mapC b c r v k
  have sub : R.ker ≤ I.range := by
    intro w
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective b.range w
    intro hy
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (v y)).mp
      (show QuotientAddGroup.mk' c.range (v y) = 0 from hy)
    obtain ⟨t,rfl⟩ := onto z
    obtain ⟨x,hx⟩ := (ex (y-b t)).mp (by rw [map_sub,k,hz,sub_self])
    refine ⟨QuotientAddGroup.mk' a.range x,?_⟩
    change QuotientAddGroup.mk' b.range (u x) = _
    rw [hx,map_sub,show QuotientAddGroup.mk' b.range (b t) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨t,rfl⟩,sub_zero]
  haveI : Finite I.range := Finite.of_surjective _ I.rangeRestrict_surjective
  rw [card_map R]
  exact Nat.mul_le_mul
    ((Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective sub)).trans
      (Nat.card_le_card_of_surjective _ I.rangeRestrict_surjective))
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

theorem bound_iff [Finite X'] {n : ℕ} :
    Nat.card (Coker a) ≤ n ↔ Nat.card X' ≤ Nat.card a.range * n := by
  rw [a.range.card_eq_card_quotient_mul_card_addSubgroup,mul_comm _ n]
  exact (Nat.mul_le_mul_right_iff (Nat.card_pos (α:=a.range))).symm

theorem onto_of_size {M N : Type} [Finite N] (g : M → N)
    (hi : Function.Injective g) (h : Nat.card N ≤ Nat.card M) : Function.Surjective g := by
  haveI := Finite.of_injective g hi
  haveI := Fintype.ofFinite M
  haveI := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective g hi) h⟩).2

theorem dual_coker [Finite X'] (P : X' →+ Char Y)
    (f : Z →+ Y) (inj : Function.Injective (P.flip.comp f))
    (van : ∀ x z, P (a x) (f z) = 0) :
    Nat.card Z ≤ Nat.card (Coker a) ∧ (Nat.card (Coker a) ≤ Nat.card Z →
      ∀ φ : Char X', (∀ x, φ (a x) = 0) → ∃ z, ∀ w, φ w = P w (f z)) := by
  let π := QuotientAddGroup.mk' a.range
  let g (z : Z) : Char (Coker a) := QuotientAddGroup.lift a.range ((P.flip.comp f) z) (by
    rintro _ ⟨x,rfl⟩
    exact van x z)
  have hi : Function.Injective g := fun _ _ he =>
    inj (AddMonoidHom.ext fun x => DFunLike.congr_fun he (π x))
  haveI := char_finite (Coker a)
  haveI := Finite.of_injective g hi
  have lo := Nat.card_le_card_of_injective g hi
  rw [char_card] at lo
  refine ⟨lo,fun up φ hφ => ?_⟩
  have onto := onto_of_size g hi (by rw [char_card]; exact up)
  let ψ : Char (Coker a) := QuotientAddGroup.lift a.range φ (by rintro _ ⟨x,rfl⟩; exact hφ x)
  obtain ⟨z,hz⟩ := onto ψ
  exact ⟨z,fun x => DFunLike.congr_fun hz.symm (π x)⟩

#print axioms coker_bound
#print axioms dual_coker
end GlobalProof.FF.Descent
end
