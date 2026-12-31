module

public import NewProof.SelmerCounts
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Conversion between cardinalities and lengths over the DVR. -/

noncomputable section
namespace NewProof.Selmer
open IsLocalRing
variable {R : Type} [CommRing R] {X : Type} [AddCommGroup X] [Module R X]

/-- This gives the coefficient action needed on H¹ in the compact
pairing from the underlying annihilation statement. -/
@[instance_reducible] def quotientAction (I : Ideal R) (zero : ∀ a ∈ I, ∀ x : X, a • x = 0) :
    Module (R ⧸ I) X :=
  Module.compHom X (Ideal.Quotient.lift I (algebraMap R (Module.End R X))
    (fun a ha => LinearMap.ext (zero a ha)))

@[instance_reducible] def coeffAction (π : R) (W : ℕ) (kill : ∀ x : X, π ^ W • x = 0) :
    Module (Coeff π W) X :=
  quotientAction ((Ideal.span {π} : Ideal R)^W) (by
    intro a ha x
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨c,rfl⟩ := ha
    rw [mul_smul,kill])

lemma coeffTower (π : R) (W : ℕ) (kill : ∀ x : X, π ^ W • x = 0) :
    let _ := coeffAction π W kill
    IsScalarTower R (Coeff π W) X := by
  let _ := coeffAction π W kill
  exact IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

variable [IsLocalRing R] {π : R}

lemma finite_killed (X : Type) [AddCommGroup X] [Module R X] [Finite X]
    (mem : π ∈ maximalIdeal R) : ∃ m : ℕ, ∀ x : X, π ^ m • x = 0 := by
  let f : ℕ → X → X := fun n x => π ^ n • x
  obtain ⟨i,j,h,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have sorted : ∃ i j, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  obtain ⟨u,v,lt,e⟩ := sorted
  have unit : IsUnit (1 - π ^ (v-u)) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sub, map_one, map_pow,
      (residue_eq_zero_iff _).mpr mem, zero_pow (by omega : v-u ≠ 0), sub_zero]
    exact one_ne_zero
  refine ⟨u,fun x => unit.smul_eq_zero.mp ?_⟩
  rw [sub_smul,one_smul,← mul_smul, ← pow_add,Nat.sub_add_cancel lt.le, sub_eq_zero]
  exact congrFun e x

lemma card_killed_one [Finite X] (gen : maximalIdeal R = Ideal.span {π})
    (zero : ∀ x : X, π • x = 0) :
    Nat.card X = Nat.card (ResidueField R) ^ len R X := by
  let _ : Module (ResidueField R) X := quotientAction (maximalIdeal R) (by
    intro a ha x
    rw [gen, Ideal.mem_span_singleton] at ha
    obtain ⟨c,rfl⟩ := ha
    rw [mul_smul,zero])
  let _ : IsScalarTower R (ResidueField R) X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : Module.Finite (ResidueField R) X := Module.Finite.of_finite
  have onto : Function.Surjective (algebraMap R (ResidueField R)) := residue_surjective
  unfold len
  rw [Module.length_eq_of_surjective onto, Module.length_eq_finrank, ENat.toNat_natCast]
  rw [Nat.card_congr (Module.finBasis (ResidueField R) X).equivFun.toEquiv,
    Nat.card_fun, Nat.card_fin]

lemma card_killed (gen : maximalIdeal R = Ideal.span {π}) (m : ℕ) :
    ∀ (Y : Type) [AddCommGroup Y] [Module R Y] [Finite Y], (∀ y : Y, π ^ m • y = 0) →
      Nat.card Y = Nat.card (ResidueField R) ^ len R Y := by
  induction m with
  | zero =>
    intro Y _ _ _ hz
    simp only [pow_zero,one_smul] at hz
    have : Subsingleton Y := ⟨fun x y => (hz x).trans (hz y).symm⟩
    simp [len,Nat.card_unique]
  | succ m ih =>
    intro Y _ _ _ hz
    let f := LinearMap.lsmul R Y π
    have k : ∀ y : f.ker, π • y = 0 := fun y => Subtype.ext y.property
    have im : ∀ y : f.range, π ^ m • y = 0 := by
      rintro ⟨_,y,rfl⟩
      apply Subtype.ext
      change π ^ m • π • y = 0
      rw [← mul_smul,← pow_succ,hz]
    have card : Nat.card Y = Nat.card (Y ⧸ f.ker) * Nat.card f.ker :=
      f.ker.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    rw [card, Nat.card_congr f.quotKerEquivRange.toEquiv,ih _ im,card_killed_one gen k,
      len_ker_range f,pow_add,mul_comm]

theorem card_len (X : Type) [AddCommGroup X] [Module R X] [Finite X]
    (gen : maximalIdeal R = Ideal.span {π}) :
    Nat.card X = Nat.card (ResidueField R) ^ len R X := by
  obtain ⟨m,h⟩ := finite_killed X (show π ∈ maximalIdeal R by
    rw [gen,Ideal.mem_span_singleton])
  exact card_killed gen m X h

/-- The standard cardinal identity is left as an explicit input.
Taking logarithms requires no real analysis. -/
theorem wiles_card_to_length [Finite (ResidueField R)] {V : Type} [Fintype V] (gen : maximalIdeal R = Ideal.span {π})
    (A B a b : ModuleCat.{0} R) (L h : V → ModuleCat.{0} R)
    [Finite A] [Finite B] [Finite a] [Finite b] [∀ v, Finite (L v)] [∀ v, Finite (h v)]
    (card : Nat.card A * Nat.card b * (∏ v, Nat.card (h v)) =
      Nat.card B * Nat.card a * (∏ v, Nat.card (L v))) :
    (len R A : ℤ) - len R B = (len R a : ℤ) - len R b +
      ∑ v, ((len R (L v) : ℤ) - len R (h v)) := by
  have size : 2 ≤ Nat.card (ResidueField R) := by
    let _ := Fintype.ofFinite (ResidueField R)
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have prod (X : V → ModuleCat.{0} R) [∀ v, Finite (X v)] :
      (∏ v, Nat.card (X v)) = Nat.card (ResidueField R) ^ (∑ v, len R (X v)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun v _ => card_len (X v) gen)
  rw [card_len A gen,card_len B gen,card_len a gen,card_len b gen,prod h,prod L,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add] at card
  have eq := Nat.pow_right_injective size card
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

#print axioms coeffTower
#print axioms card_len
#print axioms wiles_card_to_length
end NewProof.Selmer
