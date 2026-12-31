module

public import Mathlib

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

set_option maxHeartbeats 2700000

variable {σ S : Type*} [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
variable [CompleteSpace S] [T2Space S] [IsLinearTopology S S] [IsLinearTopology Sᵐᵒᵖ S]

omit [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] in
theorem hasEval_translate_variables433 (a : σ → S) (ha : HasEval a) :
    HasEval (fun i => (X i : MvPowerSeries σ S) + C (a i)) :=
  MvPowerSeries.HasEval.X.add (ha.map MvPowerSeries.WithPiTopology.continuous_C)

/-- Translation of an actual multivariate formal power series by integral
coordinates whose powers converge to zero. -/
def integralTranslate433 (a : σ → S) (ha : HasEval a) :
    MvPowerSeries σ S →+* MvPowerSeries σ S :=
  eval₂Hom MvPowerSeries.WithPiTopology.continuous_C (hasEval_translate_variables433 a ha)

/-- Evaluating translated equations at an increment gives actual evaluation
of the original equations at the translated point. -/
theorem eval_integralTranslate433 (a b : σ → S) (ha : HasEval a) (hb : HasEval b)
    (f : MvPowerSeries σ S) :
    eval₂ (RingHom.id S) b (integralTranslate433 a ha f) = eval₂ (RingHom.id S) (a + b) f := by
  let E := eval₂Hom (φ := RingHom.id S) continuous_id hb
  have hE : Continuous E := by
    dsimp only [E]
    rw [coe_eval₂Hom]
    exact continuous_eval₂ continuous_id hb
  have hcoeff : E.comp C = RingHom.id S := by
    apply RingHom.ext
    intro z
    change eval₂Hom (φ := RingHom.id S) continuous_id hb (C z) = z
    rw [coe_eval₂Hom, eval₂_C]
    rfl
  have hvar : (E : MvPowerSeries σ S → S) ∘ (fun i => X i + C (a i)) = a + b := by
    funext i
    change E (X i + C (a i)) = a i + b i
    rw [map_add]
    dsimp only [E]
    rw [coe_eval₂Hom, eval₂_C, eval₂_X]
    exact add_comm _ _
  have heq := congrFun (comp_eval₂ MvPowerSeries.WithPiTopology.continuous_C
    (hasEval_translate_variables433 a ha) hE) f
  rw [hcoeff, hvar] at heq
  simpa only [Function.comp_apply, E, coe_eval₂Hom, integralTranslate433] using heq

omit [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] [IsLinearTopology S S] [IsLinearTopology Sᵐᵒᵖ S] in
theorem continuous_native_pderiv (i : σ) :
    Continuous (MvPowerSeries.pderiv (R := S) i) := by
  apply continuous_pi
  intro d
  change Continuous (fun f : MvPowerSeries σ S => coeff d (MvPowerSeries.pderiv (R := S) i f))
  simp only [coeff_pderiv]
  exact (MvPowerSeries.WithPiTopology.continuous_coeff S (d + Finsupp.single i 1)).mul continuous_const

private theorem translatedLinearCoeff_polynomial (i : σ) (a : σ → S) (ha : HasEval a)
    (p : MvPolynomial σ S) :
    coeff (Finsupp.single i 1) (integralTranslate433 a ha (p : MvPowerSeries σ S)) =
      MvPolynomial.eval₂ (RingHom.id S) a (MvPolynomial.pderiv i p) := by
  classical
  let T := integralTranslate433 a ha
  have hC (b : S) : T (C b) = C b := by
    dsimp only [T, integralTranslate433]
    rw [coe_eval₂Hom, eval₂_C]
  have hX (j : σ) : T (X j) = X j + C (a j) := by
    dsimp only [T, integralTranslate433]
    rw [coe_eval₂Hom, eval₂_X]
  have hconst (q : MvPolynomial σ S) : constantCoeff (T q) = MvPolynomial.eval₂ (RingHom.id S) a q := by
    have he : constantCoeff.comp (T.comp MvPolynomial.coeToMvPowerSeries.ringHom) =
        MvPolynomial.eval₂Hom (RingHom.id S) a := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp [hC, MvPolynomial.eval₂Hom_C]
      · intro j
        simp [hX]
    exact DFunLike.congr_fun he q
  have hcoefX (g : MvPowerSeries σ S) (j : σ) :
      coeff (Finsupp.single i 1) (g * X j) = if j = i then constantCoeff g else 0 := by
    simp only [MvPowerSeries.X, coeff_mul_monomial, Finsupp.single_le_iff, mul_one]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  change coeff (Finsupp.single i 1) (T p) = _
  induction p using MvPolynomial.induction_on with
  | C b =>
    simp [hC, coeff_C, Finsupp.single_ne_zero.mpr one_ne_zero]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hX, mul_add, map_add,
      hcoefX, coeff_mul_C, hp, MvPolynomial.pderiv_mul, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hconst p]
    by_cases h : j = i
    · subst j
      simp [add_comm]
    · simp [h]

/-- The genuine first coefficient at a translated point is evaluation of
Mathlib's actual power-series partial derivative. -/
theorem translatedLinearCoeff_eq_eval_native_pderiv (i : σ) (a : σ → S) (ha : HasEval a)
    (f : MvPowerSeries σ S) :
    coeff (Finsupp.single i 1) (integralTranslate433 a ha f) =
      eval₂ (RingHom.id S) a (MvPowerSeries.pderiv (R := S) i f) := by
  have hT : Continuous (integralTranslate433 a ha) := by
    unfold integralTranslate433
    rw [coe_eval₂Hom]
    exact continuous_eval₂ MvPowerSeries.WithPiTopology.continuous_C (hasEval_translate_variables433 a ha)
  have hL : Continuous (fun g : MvPowerSeries σ S => coeff (Finsupp.single i 1) (integralTranslate433 a ha g)) :=
    (MvPowerSeries.WithPiTopology.continuous_coeff S (Finsupp.single i 1)).comp hT
  have hR : Continuous (fun g : MvPowerSeries σ S => eval₂ (RingHom.id S) a (MvPowerSeries.pderiv (R := S) i g)) :=
    (continuous_eval₂ continuous_id ha).comp (continuous_native_pderiv i)
  have hd : DenseRange (fun p : MvPolynomial σ S => (p : MvPowerSeries σ S)) :=
    MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries
  have h := hd.equalizer hL hR (by
    funext p
    change coeff (Finsupp.single i 1) (integralTranslate433 a ha (p : MvPowerSeries σ S)) =
      eval₂ (RingHom.id S) a (MvPowerSeries.pderiv (R := S) i (p : MvPowerSeries σ S))
    rw [MvPowerSeries.pderiv_coe, eval₂_coe, translatedLinearCoeff_polynomial])
  exact congrFun h f

#print axioms eval_integralTranslate433
#print axioms translatedLinearCoeff_eq_eval_native_pderiv

end LiftingCharZero.PadicFixedDeterminant
