module

public import IntegralPowerSeriesTaylor
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Filter

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

variable {σ S : Type*} [NormedCommRing S] [NormOneClass S]

/-- An open unit polydisc point is in the domain of formal-series evaluation. -/
theorem hasEval_of_norm_lt_one [Finite σ] (a : σ → S) (ha : ∀ i, ‖a i‖ < 1) :
    HasEval a := by
  refine ⟨fun i => ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_pow_le _)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ha i))
  · rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot

variable [IsLinearTopology S S] [IsLinearTopology Sᵐᵒᵖ S]

omit [NormOneClass S] in
private theorem hasEval_translate_variables (a : σ → S) (ha : HasEval a) :
    HasEval (fun i => (X i : MvPowerSeries σ S) + C (a i)) :=
  MvPowerSeries.HasEval.X.add (ha.map MvPowerSeries.WithPiTopology.continuous_C)

variable [CompleteSpace S]

/-- Translation of an actual multivariate formal power series by a point of
its open unit polydisc. The map is defined by convergent evaluation in the
linearly topologized formal series ring. -/
def integralTranslate (a : σ → S) (ha : HasEval a) :
    MvPowerSeries σ S →+* MvPowerSeries σ S :=
  eval₂Hom MvPowerSeries.WithPiTopology.continuous_C (hasEval_translate_variables a ha)

omit [NormOneClass S] in
/-- Substitution by translated variables agrees with evaluation at the
translated point. -/
theorem eval_integralTranslate (a b : σ → S) (ha : HasEval a) (hb : HasEval b)
    (f : MvPowerSeries σ S) :
    eval₂ (RingHom.id S) b (integralTranslate a ha f) = eval₂ (RingHom.id S) (a + b) f := by
  let E := eval₂Hom (φ := RingHom.id S) continuous_id hb
  have hE : Continuous E := by
    dsimp only [E]
    rw [coe_eval₂Hom]
    exact continuous_eval₂ continuous_id hb
  have hcoeff : E.comp (C) = RingHom.id S := by
    ext z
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
    (hasEval_translate_variables a ha) hE) f
  rw [hcoeff, hvar] at heq
  simpa only [Function.comp_apply, E, coe_eval₂Hom, integralTranslate] using heq

/-- Coefficient of the translated linear term at the given point. -/
def translatedLinearCoeff (f : MvPowerSeries σ S) (a : σ → S) (ha : HasEval a) (i : σ) : S :=
  coeff (Finsupp.single i 1) (integralTranslate a ha f)

variable [IsUltrametricDist S]

/-- Closed-ball Taylor estimate at any centre admitting convergent
formal-series evaluation. Every element of the coefficient ring has norm at
most one, as for the valuation ring of a nonarchimedean field. -/
theorem eval_integral_taylor_on_polydisc [Fintype σ] (normIntegral : ∀ z : S, ‖z‖ ≤ 1)
    (f : MvPowerSeries σ S) (a x y : σ → S) (ha : HasEval a)
    (r D : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hD : 0 ≤ D)
    (hx : ∀ i, ‖x i - a i‖ ≤ r) (hy : ∀ i, ‖y i - a i‖ ≤ r)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖eval₂ (RingHom.id S) x f - eval₂ (RingHom.id S) y f -
      ∑ i : σ, translatedLinearCoeff f a ha i * (x i - y i)‖ ≤ r * D := by
  let x' := x - a
  let y' := y - a
  have hx' : HasEval x' := hasEval_of_norm_lt_one x' fun i => (hx i).trans_lt hr1
  have hy' : HasEval y' := hasEval_of_norm_lt_one y' fun i => (hy i).trans_lt hr1
  have hxx : a + x' = x := by funext i; change a i + (x i - a i) = x i; abel
  have hyy : a + y' = y := by funext i; change a i + (y i - a i) = y i; abel
  have hdiff (i : σ) : x' i - y' i = x i - y i := by
    change (x i - a i) - (y i - a i) = x i - y i
    abel
  have h := eval_integral_taylor_at_zero (RingHom.id S) continuous_id (integralTranslate a ha f)
    (fun d => normIntegral _) x' y' hx' hy' r D hr hr1.le hD hx hy
    (fun i => hdiff i ▸ hxy i)
  rw [eval_integralTranslate a x' ha hx', eval_integralTranslate a y' ha hy', hxx, hyy] at h
  simpa only [RingHom.id_apply, hdiff, translatedLinearCoeff] using h

#print axioms eval_integralTranslate
#print axioms eval_integral_taylor_on_polydisc

end LiftingCharZero.PadicFixedDeterminant
