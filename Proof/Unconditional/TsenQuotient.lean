module

public import Unconditional.TsenNorm
public import Unconditional.TsenCarry

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField Module Algebra
set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 960000

theorem finite_extension (C F E : Type) [Field C] [Field F] [Field E]
    [Algebra C F] [Algebra F E] [Algebra C E] [IsScalarTower C F E]
    [IsFunctionField C F] [FiniteDimensional F E] : IsFunctionField C E := by
  obtain ⟨x,hx,-⟩ := IsFunctionField.exists_transcendental_finiteDimensional (k:=C) (K:=F)
  have hx' : Transcendental C (algebraMap F E x) := by
    exact (transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx
  have h := trdeg_add_eq (A:=E) C F
  rw [trdeg_eq_one (k:=C) (K:=F),trdeg_eq_zero,add_zero] at h
  have hb : IsTranscendenceBasis C
      ((↑) : ({algebraMap F E x} : Set E) → E) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff (⟨_, rfl⟩ : ({algebraMap F E x} : Set E))).2 hx')
      (by rw [← h, Cardinal.mk_singleton])
  have halg := hb.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have := essFiniteType (k:=C) (K:=F)
  have : Algebra.EssFiniteType C E := Algebra.EssFiniteType.comp C F E
  have : Algebra.EssFiniteType (IntermediateField.adjoin C {algebraMap F E x}) E :=
    Algebra.EssFiniteType.of_comp C _ E
  exact ⟨_,hx',Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

theorem p_quotient {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    (hp : IsPGroup p G) (hn : 1 < Nat.card G) :
    ∃ ν : G →* Multiplicative (ZMod p), Function.Surjective ν ∧
      Nat.card ν.ker < Nat.card G := by
  obtain ⟨n,cn⟩ := IsPGroup.iff_card.mp hp
  cases n with
  | zero => simp [cn] at hn
  | succ n =>
    have hd : p^n ∣ Nat.card G := by rw [cn,pow_succ]; exact dvd_mul_right _ _
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime p hd
    have hi : H.index = p := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=H))
      rw [H.card_mul_index,hH,cn,pow_succ]
    haveI : H.Normal := Subgroup.normal_of_index_eq_minFac_card (by
      rw [hi,cn,(Fact.out : p.Prime).pow_minFac (Nat.succ_ne_zero _)])
    have hq : Nat.card (G ⧸ H) = p := hi
    have e : Nonempty ((G ⧸ H) ≃* Multiplicative (ZMod p)) := by
      exact ⟨mulEquivOfPrimeCardEq hq (by change Nat.card (ZMod p) = p; rw [Nat.card_eq_fintype_card,ZMod.card])⟩
    obtain ⟨e⟩ := e
    let ν := e.toMonoidHom.comp (QuotientGroup.mk' H)
    have ker : ν.ker = H := by
      ext g
      change e (QuotientGroup.mk' H g) = 1 ↔ _
      rw [map_eq_one_iff e e.injective]
      exact QuotientGroup.eq_one_iff g
    refine ⟨ν,e.surjective.comp (QuotientGroup.mk'_surjective H),?_⟩
    rw [ker,hH,cn]
    exact pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt n.lt_succ_self

#print axioms p_quotient
end GlobalProof.FF.Tsen
end
