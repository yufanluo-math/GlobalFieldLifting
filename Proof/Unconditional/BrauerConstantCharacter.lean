module

public import GlobalProof.ResidueDegreeFinite
public import GroundTheory.LocalFields.CompletedUnramified
public import Unconditional.BrauerConstantAction

@[expose] public section


/-! The constant-field character normalized at each prime. Its value
on local arithmetic Frobenius is the degree of the prime, even when
the chosen finite base field is smaller than the full field of constants. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Local Filter
open scoped Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem finite_coordinate {k l G : Type} [Field k] [Finite k] [Field l] [Algebra k l]
    [Group G] [TopologicalSpace G] (f : G →* Gal(l/k)) [IsAlgClosed l]
    (lc : ∀ z : l, IsLocallyConstant (fun g => f g z)) (m : ℕ) [NeZero m] :
    ∃ ν : G →* Multiplicative (ZMod m), IsLocallyConstant ν ∧
      (∀ (g : G) (i : ℕ), (∀ x : l, x^(Nat.card k ^ m) = x → f g x = x^(Nat.card k ^ i)) →
      ν g = Multiplicative.ofAdd (i : ZMod m)) ∧
      ∀ g, ν g = 1 → ∀ x : l, x^(Nat.card k ^ m) = x → f g x = x := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Fintype k := Fintype.ofFinite k
  let E := FiniteField.Extension k p m
  let j : E →ₐ[k] l := IsAlgClosed.lift
  let : Algebra E l := j.toRingHom.toAlgebra
  let : IsScalarTower k E l := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  let τ := FiniteField.Extension.frob k p m
  have ord : τ ^ m = 1 := by
    have e : orderOf τ = m :=
      (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic k E).trans (FiniteField.finrank_extension k p m)
    exact (congrArg (fun n : ℕ => τ ^ n) e.symm).trans (pow_orderOf_eq_one τ)
  let c := cyclic τ m ord
  have hc : c (Multiplicative.ofAdd 1) = τ := cyclic_generator _ _ _
  have bij : Function.Bijective c := by
    let : Fintype (Multiplicative (ZMod m)) := Fintype.ofFinite _
    refine (Fintype.bijective_iff_surjective_and_card c).mpr ⟨?_,?_⟩
    · intro σ
      obtain ⟨i,_,e⟩ := FiniteField.Extension.exists_frob_pow_eq k p m σ
      exact ⟨(Multiplicative.ofAdd (1 : ZMod m))^i,by rw [map_pow,hc]; exact e⟩
    · rw [Fintype.card_eq_nat_card,Nat.card_congr (Multiplicative.toAdd : _ ≃ ZMod m),
        Nat.card_eq_fintype_card,ZMod.card,FiniteField.card_algEquiv_extension]
  let e := MulEquiv.ofBijective c bij
  let r := (AlgEquiv.restrictNormalHom E).comp f
  have he (g : G) (y : E) : algebraMap E l (r g y) = f g (algebraMap E l y) :=
    AlgEquiv.restrictNormal_commutes (f g) E y
  refine ⟨e.symm.toMonoidHom.comp r,?_,?_,?_⟩
  · refine IsLocallyConstant.comp (f:=r) ?_ e.symm.toMonoidHom
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have ev : ∀ᶠ h in nhds g, ∀ y : E,
        f h (algebraMap E l y) = f g (algebraMap E l y) :=
      Filter.eventually_all.mpr (fun y => (lc _).eventually_eq g)
    filter_upwards [ev] with h h'
    exact DFunLike.ext _ _ fun y => (algebraMap E l).injective
      ((he h y).trans ((h' y).trans (he g y).symm))
  · intro g i h
    change e.symm (r g) = _
    apply e.symm_apply_eq.mpr
    have hi : Multiplicative.ofAdd (i : ZMod m) = (Multiplicative.ofAdd (1 : ZMod m)) ^ i := by
      rw [← ofAdd_nsmul,nsmul_eq_mul,mul_one]
    change r g = c _
    rw [hi,map_pow,hc]
    apply DFunLike.ext
    intro y
    let : Fintype E := Fintype.ofFinite E
    have card : Fintype.card E = Nat.card k ^ m := by
      rw [Module.card_eq_pow_finrank (K:=k),FiniteField.finrank_extension,Nat.card_eq_fintype_card]
    have hy : (algebraMap E l y)^(Nat.card k ^ m) = algebraMap E l y := by
      rw [← card,← map_pow,FiniteField.pow_card]
    have iterate (i : ℕ) : (τ ^ i) y = y ^ (Nat.card k ^ i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ,AlgEquiv.mul_apply,show τ y = y ^ Nat.card k from
          FiniteField.Extension.frob_apply k p m,map_pow,ih,← pow_mul,← pow_succ]
    apply (algebraMap E l).injective
    rw [he,h _ hy,iterate,map_pow]
  · intro g hg x hx
    change e.symm (r g) = 1 at hg
    have hr : r g = 1 := by rw [e.symm_apply_eq.mp hg,map_one]
    let : Fintype E := Fintype.ofFinite E
    have card : Nat.card E = Nat.card k ^ m := by
      rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k),
        FiniteField.finrank_extension,Nat.card_eq_fintype_card]
    rw [← card] at hx
    obtain ⟨y,rfl⟩ := GroundTheory.LocalField.mem_range_of_pow_card_eq_self hx
    exact (he g y).symm.trans (by rw [hr]; rfl)

open ValuativeRel GroundTheory.LocalField Normalize
variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem constant_character (m : ℕ) [NeZero m] :
    ∃ ν : Γ →* Multiplicative (ZMod m), IsLocallyConstant ν ∧
      (∀ {a : Point K} {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
        [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
        (C : LocalComparison a F E) (g : Gal(E/F)),
        (ν (C.e g).val).toAdd = (intrinsicPrime k a.v).deg * deg F E m g) ∧
      (∀ (g : Γ) (i : ℕ), (∀ x : AlgebraicClosure K, x^(Nat.card k ^ m) = x →
        g x = x^(Nat.card k ^ i)) → ν g = Multiplicative.ofAdd (i : ZMod m)) ∧
      ∀ g, ν g = 1 → ∀ x : AlgebraicClosure K, x^(Nat.card k ^ m) = x → g x = x := by
  let f : Γ →* Gal(AlgebraicClosure K/k) := AlgEquiv.restrictScalarsHom k
  obtain ⟨ν,hν,h,fix⟩ := finite_coordinate f (fun x => gal_eval_lc K x) m
  refine ⟨ν,hν,?_,h,fix⟩
  intro a F E _ _ _ _ _ _ _ C g
  have hh := h (C.e g).val ((intrinsicPrime k a.v).deg * (deg F E m g).val)
    (fun x hx => constant_action C (residue_card C k) g x hx)
  rw [hh,Nat.cast_mul,ZMod.natCast_zmod_val]
  rfl

#print axioms constant_character
end GlobalProof.FF.Brauer
end
