module

public import NewProof.TemporaryDirection
public import NewProof.InertiaLemma

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Recovering the split-prime coordinates from the tame presentation

For the dyadic self-cup calculation the small quotient already enforces
the mod-four cyclotomic condition. The two additive characters are
constructed in the finite tame presentation itself.
-/
noncomputable section
namespace NewProof.Temporary
open Moving Inertia
variable {G P B : Type} [Group G] [TopologicalSpace G]
    {X : Sites G P B} {r : B} {p m q : ℕ} {inv : Invariants X m}
    {u : X.decomp r → ZMod m}

theorem tame_character [NeZero m] (T : Mixed.PrimeData X r p q) (hq : (q : ZMod m) = 1)
    (a b : ZMod m) :
    ∃ f : LocalHom X r (ZMod m), f.val (atFrob X r) = a ∧ f.val (atInertia X r) = b := by
  have h : Multiplicative.ofAdd a * Multiplicative.ofAdd b * (Multiplicative.ofAdd a)⁻¹ =
      Multiplicative.ofAdd b ^ q := by
    rw [mul_comm (Multiplicative.ofAdd a),mul_inv_cancel_right]
    apply Multiplicative.toAdd.injective
    change b = q • b
    rw [nsmul_eq_mul,hq,one_mul]
  obtain ⟨f,hc,_,hf,ht⟩ := T.tame.realize _ _ h
  exact ⟨⟨fun x => (f x).toAdd,hc.comp Multiplicative.toAdd,
    by intro x y; rw [map_mul]; rfl⟩,congrArg Multiplicative.toAdd hf,congrArg Multiplicative.toAdd ht⟩

theorem tame_coordinates [NeZero m] (T : Mixed.PrimeData X r p q) (hq : (q : ZMod m) = 1) :
    Nonempty (Coordinates X r m) := by
  obtain ⟨u,hf,ht⟩ := tame_character T hq 1 0
  obtain ⟨v,kf,kt⟩ := tame_character T hq 0 1
  exact ⟨u,v,hf,ht,kf,kt⟩

variable {M : Type} [AddCommGroup M] [Module (ZMod m) M] [Finite M]

theorem tame_kill (T : Mixed.PrimeData X r p q) (hm : ∃ k : ℕ, m = p^k) (f : LocalHom X r M) :
    ∃ F : X.decomp r →* Multiplicative M, (∀ x, (F x).toAdd = f.val x) ∧
      IsLocallyConstant F ∧ T.tame.W ≤ F.ker := by
  let F := MonoidHom.mk' (fun x => Multiplicative.ofAdd (f.val x))
    (by intro x y; rw [f.add]; rfl)
  have hc : IsLocallyConstant F := f.lc.comp Multiplicative.ofAdd
  refine ⟨F,fun _ => rfl,hc,?_⟩
  intro x hx
  obtain ⟨e,he⟩ := T.tame.wild F hc x hx
  have hp : F x ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    exact ZModModule.char_nsmul_eq_zero m (f.val x)
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one he)
  obtain ⟨k,rfl⟩ := hm
  rw [(T.coprime.pow k e).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

theorem tame_generated (T : Mixed.PrimeData X r p q) (hm : ∃ k : ℕ, m = p^k) :
    SplitCup.Generated X r m := by
  intro M add mod fin f g hf ht
  obtain ⟨F,eF,cF,wF⟩ := tame_kill T hm f
  obtain ⟨H,eH,cH,wH⟩ := tame_kill T hm g
  have h : F = H := by
    apply T.tame.unique _ _ cF cH wF wH
    · exact Multiplicative.toAdd.injective ((eF _).trans (hf.trans (eH _).symm))
    · exact Multiplicative.toAdd.injective ((eF _).trans (ht.trans (eH _).symm))
  exact funext fun x => ((eF x).symm.trans (congrArg Multiplicative.toAdd
    (DFunLike.congr_fun h x))).trans (eH x)

variable [NeZero m]

theorem split_cup_facts (T : Mixed.PrimeData X r p q)
    (hm : ∃ k : ℕ, m = p^k) (hq : (q : ZMod m) = 1) (hq₄ : m = p → p = 2 → (q : ZMod 4) = 1)
    (ar : ScalarFacts X r (1 : G →* (ZMod m)ˣ) inv u) (hd : SplitCup.Boundaries X r m (inv r)) :
    Nonempty (SplitCup.Facts X r p m (inv r)) := by
  obtain ⟨v,hv,ht⟩ := tame_character T hq 0 1
  obtain ⟨E,_,⟨k⟩⟩ := ar.kum
  let f : LocalHom X r (ZMod m) := ⟨u,k.ulc,k.unram⟩
  let c : Coordinates X r m := ⟨f,v,ar.frob,ar.unram _ (X.τmem r),hv,ht⟩
  exact ⟨c,tame_generated T hm,hd,⟨E,inferInstance,⟨k⟩⟩,fun e hp => tame_coordinates T (hq₄ e hp)⟩

#print axioms split_cup_facts
end NewProof.Temporary
end
