module

public import Unconditional.FrobCount
public import GlobalProof.CGPlaces

@[expose] public section


/-! Enlarging the field of constants and choosing the admissible degrees. -/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField
open scoped Classical

variable {F C E : Type} [Field F] [Field C] [Field E]

theorem extend (F : Type) [Field F] [Algebra F E] [Algebra F C] [Algebra C E]
    [IsScalarTower F C E] [Algebra.IsAlgebraic F C] [IsFunctionField F E] :
    IsFunctionField C E := by
  obtain ⟨x,hx,-⟩ := IsFunctionField.exists_transcendental_finiteDimensional (k:=F) (K:=E)
  have hx' : Transcendental C x := hx.extendScalars C
  have h := trdeg_add_eq (A:=E) F C
  rw [trdeg_eq_zero,zero_add,trdeg_eq_one (k:=F) (K:=E)] at h
  have hb : IsTranscendenceBasis C ((↑) : ({x} : Set E) → E) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hx')
      (by rw [h, Cardinal.mk_singleton])
  have halg := hb.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have := essFiniteType (k:=F) (K:=E)
  have : Algebra.EssFiniteType C E := Algebra.EssFiniteType.of_comp F C E
  have : Algebra.EssFiniteType (IntermediateField.adjoin C {x}) E :=
    Algebra.EssFiniteType.of_comp C _ E
  exact ⟨⟨x,hx',Algebra.finite_of_essFiniteType_of_isAlgebraic⟩⟩

theorem constant_power [Finite F] [Finite C] [Algebra F C]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP F ℓ] (g : Gal(C/F)) (N : ℕ) :
    ∃ n ≥ N, ∀ b : C, g b = b^(ℓ^n) := by
  letI := Fintype.ofFinite F
  letI := ZMod.algebra F ℓ
  let d := Module.finrank (ZMod ℓ) F
  have hd : 0 < d := Module.finrank_pos
  have hF : Fintype.card F = ℓ^d := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K:=ZMod ℓ), Nat.card_zmod]
  let f := FiniteField.frobeniusAlgEquivOfAlgebraic F C
  obtain ⟨i,hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F C).surjective g
  have hi' : f^i.val = g := hi
  have hp : 0 < orderOf f := orderOf_pos _
  let j := i.val + orderOf f * N
  have hj : N ≤ j := le_trans (Nat.le_mul_of_pos_left N hp) (Nat.le_add_left _ _)
  have eq : f^j = g := by
    dsimp [j]
    rw [pow_add,pow_mul,pow_orderOf_eq_one,one_pow,mul_one,hi']
  refine ⟨d*j,hj.trans (Nat.le_mul_of_pos_left j hd),?_⟩
  intro b
  rw [← eq,pow_mul,← hF]
  unfold f
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

theorem constant_degrees [Finite F] [Algebra F E] [IsFunctionField F E]
    (ℓ : ℕ) [Fact ℓ.Prime] [CharP F ℓ] (g : Gal(E/F)) (N : ℕ) :
    ∃ n ≥ N, ∀ c : algebraicClosure F E, g c.val = c.val ^ (ℓ^n) := by
  haveI : Finite (algebraicClosure F E) := Module.finite_of_finite F
  obtain ⟨n,hn,h⟩ := constant_power ℓ g.algebraicClosure N
  refine ⟨n,hn,fun c => ?_⟩
  exact congrArg (algebraMap (algebraicClosure F E) E) (h c) |>.trans (map_pow _ _ _)

#print axioms extend
#print axioms constant_degrees
end GlobalProof.FF.Count
end
