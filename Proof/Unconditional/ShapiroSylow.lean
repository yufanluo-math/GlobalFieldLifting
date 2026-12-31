module

public import Unconditional.ShapiroOpen
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]


set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

theorem units_p (x : (ZMod (p^1))ˣ) {n : ℕ} (hx : x ^ (p^n) = 1) : x = 1 := by
  have hc : Nat.card (ZMod (p^1))ˣ = p - 1 := by
    refine (congrArg (fun m : ℕ => Nat.card (ZMod m)ˣ) (pow_one p)).trans ?_
    exact (Nat.card_eq_fintype_card (α:=(ZMod p)ˣ)).trans (ZMod.card_units p)
  have hd := orderOf_dvd_natCard x
  rw [hc] at hd
  have ht : p.Coprime (p-1) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (by
      intro h
      have hp := (Fact.out : p.Prime).one_lt
      have := Nat.le_of_dvd (by omega : 0 < p-1) h
      omega)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (ht.pow_left n)
    (orderOf_dvd_of_pow_eq_one hx) hd)

theorem open_sylow (A : Action ℤ G) [Finite A.M]
    (χ : G →* (ZMod (p^1))ˣ) (hc : IsLocallyConstant χ) :
    ∃ J : Subgroup G, IsOpen (J : Set G) ∧ ¬ p ∣ J.index ∧
      (∀ g ∈ J, χ g = 1) ∧ ∀ g ∈ J, ∃ n : ℕ, A.act (g^(p^n)) = 1 := by
  haveI : Finite (A.M ≃ₗ[ℤ] A.M) := Finite.of_injective _ DFunLike.coe_injective
  let f := A.act.prod χ
  let P : Sylow p f.range := Classical.arbitrary _
  let J := (P : Subgroup f.range).comap f.rangeRestrict
  have lc : IsLocallyConstant f.rangeRestrict := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have h := finite_pi (f:=fun t x => A.act t x) A.lc
    filter_upwards [h.eventually_eq g,hc.eventually_eq g] with t ht hu
    exact Subtype.ext (Prod.ext (LinearEquiv.ext (congrFun ht)) hu)
  have hp (g : G) (hg : g ∈ J) :
      ∃ n : ℕ, A.act (g^(p^n)) = 1 ∧ χ g = 1 := by
    obtain ⟨n,hn⟩ := P.isPGroup' ⟨f.rangeRestrict g,hg⟩
    have he : f g ^ (p^n) = 1 := congrArg (fun x : (P : Subgroup f.range) => x.val.val) hn
    rw [← map_pow] at he
    have hh : χ (g^(p^n)) = 1 := congrArg Prod.snd he
    rw [map_pow] at hh
    exact ⟨n,congrArg Prod.fst he,units_p _ hh⟩
  refine ⟨J,lc (P : Set f.range),?_,fun g hg => (hp g hg).choose_spec.2,
    fun g hg => ⟨_,(hp g hg).choose_spec.1⟩⟩
  unfold J
  rw [Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective]
  exact P.not_dvd_index

#print axioms open_sylow
end GlobalProof.FF.Shapiro
end
