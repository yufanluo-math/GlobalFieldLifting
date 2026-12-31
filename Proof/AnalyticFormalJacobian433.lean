module

public import AnalyticFormalSeries433
public import FormalJacobianTranslation433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

set_option maxHeartbeats 3000000

variable {R K σ : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
variable [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

omit [CompleteSpace R] [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R] in
private theorem hasEval_of_integral_norm_lt_one (a : σ → R) (ha : ∀ j, ‖a j‖ < 1) :
    HasEval a := by
  refine ⟨fun j => ?_, ?_⟩
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_pow_le _)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ha j))
  · rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot

/-- On the open unit polydisc the Fréchet derivative of the actual analytic
evaluation is the evaluation of the actual formal Jacobian. The integral
embedding contains the open unit ball of the fraction field. -/
theorem fderiv_integral_formal_evaluation_eq_jacobian
    (i : R →+* K) (hi : Isometry i) (hint : ∀ r : R, ‖i r‖ ≤ 1)
    (hball : ∀ x : K, ‖x‖ < 1 → ∃ y : R, i y = x)
    (f : MvPowerSeries σ R) (a : σ → R) (ha : ∀ j, ‖a j‖ < 1)
    (x : σ → K) :
    fderiv K (fieldFormalEvaluation (MvPowerSeries.map i f)) (fun j => i (a j)) x =
      ∑ j : σ, i (eval₂ (RingHom.id R) a (pderiv (R := R) j f)) * x j := by
  let aK : σ → K := fun j => i (a j)
  let F := fieldFormalEvaluation (MvPowerSeries.map i f)
  let haEval := hasEval_of_integral_norm_lt_one a ha
  let g := integralTranslate433 a haEval f
  let G := fieldFormalEvaluation (MvPowerSeries.map i g)
  have hG : ∀ d, ‖coeff d (MvPowerSeries.map i g)‖ ≤ 1 := fun d => by
    rw [coeff_map]
    exact hint _
  have heq : (fun y : σ → K => F (aK + y)) =ᶠ[𝓝 0] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : σ → K) (by norm_num : (0 : ℝ) < 1)] with y hy
    have hyn : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    obtain ⟨b, hb⟩ := Classical.axiomOfChoice
      (fun j => hball (y j) ((pi_norm_lt_iff zero_lt_one).mp hyn j))
    have hbSmall (j : σ) : ‖b j‖ < 1 := by
      rw [← hi.norm_map_of_map_zero (map_zero i), hb]
      exact (pi_norm_lt_iff zero_lt_one).mp hyn j
    have hbEval := hasEval_of_integral_norm_lt_one b hbSmall
    have hsum : (fun j => i ((a + b) j)) = aK + y := by
      funext j
      change i (a j + b j) = i (a j) + y j
      rw [map_add, hb]
    have hGval : i (eval₂ (RingHom.id R) b g) = G y := by
      rw [fieldFormalEvaluation_agrees_with_integral_eval i hi.continuous b hbEval g]
      congr
      exact funext hb
    have hFval : i (eval₂ (RingHom.id R) (a + b) f) = F (aK + y) := by
      rw [fieldFormalEvaluation_agrees_with_integral_eval i hi.continuous (a + b) (haEval.add hbEval) f, hsum]
    have hs := congrArg i (eval_integralTranslate433 a b haEval hbEval f)
    exact hFval.symm.trans (hs.symm.trans hGval)
  calc
    fderiv K F aK x = fderiv K (fun y => F (aK + y)) 0 x := by
      rw [fderiv_comp_add_left, add_zero]
    _ = fderiv K G 0 x := congrArg (fun L : (σ → K) →L[K] K => L x) (heq.fderiv_eq)
    _ = ∑ j : σ, coeff (Finsupp.single j 1) (MvPowerSeries.map i g) * x j :=
      fderiv_fieldFormalEvaluation_zero _ hG x
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_map, show g = integralTranslate433 a haEval f from rfl,
        translatedLinearCoeff_eq_eval_native_pderiv]

#print axioms fderiv_integral_formal_evaluation_eq_jacobian

end LiftingCharZero.PadicFixedDeterminant
