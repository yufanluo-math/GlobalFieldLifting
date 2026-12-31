module

public import Unconditional.FrobCoset

@[expose] public section


/-!
# Frobenius in a normal extension of a rational function field

The rational presentation is allowed to be inseparable. The residue field
of the intermediate field fixed by the requested automorphism has exactly
the cardinality given by the period of the rational parameter.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField IsLocalRing
open scoped Classical
variable {F E K : Type} [Field F] [Finite F] [Field E] [Field K]
    [Algebra (RatFunc F) E] [FiniteDimensional (RatFunc F) E] [Normal (RatFunc F) E]

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem normal (σ : Gal(E/(RatFunc F))) [Infinite K] (i : K →+* E)
    (hi : ∀ b, σ (i b) = i b)
    (ht : ∃ t, i t = algebraMap (RatFunc F) E RatFunc.X) (N : ℕ) :
    ∃ w : ValuationSubring E, w.comap i ≠ ⊤ ∧ N < Nat.card (ResidueField (w.comap i)) ∧
      Matches w σ (Nat.card (ResidueField (w.comap i))) := by
  letI : Algebra F E := ((algebraMap (RatFunc F) E).comp (algebraMap F (RatFunc F))).toAlgebra
  letI : IsScalarTower F (RatFunc F) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsFunctionField F E := functionField_model F
  let C := algebraicClosure F E
  haveI : Finite C := Module.finite_of_finite F
  haveI : IsFunctionField C E := extend F
  let ℓ := ringChar F
  have hl : Nat.Prime ℓ := (CharP.char_is_prime_or_zero F ℓ).resolve_right
    (CharP.ringChar_ne_zero_of_finite F)
  letI : Fact ℓ.Prime := ⟨hl⟩
  letI : CharP C ℓ := charP_of_injective_ringHom (algebraMap F C).injective ℓ
  letI : CharP E ℓ := charP_of_injective_ringHom (algebraMap F E).injective ℓ
  have hu : Transcendental F (algebraMap (RatFunc F) E RatFunc.X) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc F) E).injective).mpr
      RatFunc.transcendental_X
  have ha (c : F) : ∃ b : C, algebraMap (RatFunc F) E (RatFunc.C c) = algebraMap C E b :=
    ⟨algebraMap F C c, rfl⟩
  have hp (g : Gal(E/(RatFunc F))) : Preserves C g.toRingEquiv :=
    fun b => ⟨(g.restrictScalars F).algebraicClosure b, rfl⟩
  obtain ⟨n,hn,x,hx,hfull,hmatch⟩ :=
    realize ℓ σ (algebraicClosure.algebraicClosure_eq_bot F E) (hu.extendScalars C)
      ha hp (constant_degrees ℓ (σ.restrictScalars F)) (N+1)
  obtain ⟨t,ht⟩ := ht
  rw [← ht] at hx hfull
  have hn' := fixed_norm x i (show 0 < n by omega) t hx hfull σ hmatch hi
  refine ⟨x.1.ring,comap_ne_top x i,?_,?_⟩
  · rw [hn']
    exact lt_trans (show N < n by omega) (Nat.lt_pow_self hl.one_lt)
  · rw [hn']
    exact hmatch

#print axioms normal
end GlobalProof.FF.Count
end
