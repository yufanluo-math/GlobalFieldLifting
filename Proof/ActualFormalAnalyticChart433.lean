module

public import AnalyticFormalJacobian433
public import AnalyticFreeCoordinateChart433
public import InvertibleSelectedMinor433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology ENNReal

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries Matrix

set_option maxHeartbeats 4100000

variable {R K c u : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
variable [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [Fintype c] [DecidableEq c] [Fintype u]

/-- At an actual zero of integral formal equations, a nonzero evaluation of
their actual selected formal Jacobian gives an analytic chart with exactly
the remaining coordinates free. -/
theorem exists_analytic_chart_at_integral_formal_zero
    (i : R →+* K) (hi : Isometry i) (hint : ∀ r : R, ‖i r‖ ≤ 1)
    (hball : ∀ x : K, ‖x‖ < 1 → ∃ y : R, i y = x)
    (f : c → MvPowerSeries (c ⊕ u) R) (a : (c ⊕ u) → R)
    (ha : ∀ j, ‖a j‖ < 1) (hEval : HasEval a)
    (hzero : ∀ j, eval₂ (RingHom.id R) a (f j) = 0)
    (hminor : eval₂ (RingHom.id R) a
      (Matrix.of fun j k => pderiv (R := R) (Sum.inl k : c ⊕ u) (f j)).det ≠ 0) :
    let aK : (c ⊕ u) → K := fun j => i (a j)
    let F (z : (c ⊕ u) → K) (j : c) := fieldFormalEvaluation (MvPowerSeries.map i (f j)) z
    let free (z : (c ⊕ u) → K) (j : u) := z (Sum.inr j)
    ∃ chart : (u → K) → ((c ⊕ u) → K),
      AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
      (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
      (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z) ∧
      Fintype.card (c ⊕ u) - Fintype.card c = Fintype.card u := by
  classical
  let E := (c ⊕ u) → K
  let aK : E := fun j => i (a j)
  let g (j : c) := fieldFormalEvaluation (MvPowerSeries.map i (f j))
  let F (z : E) (j : c) := g j z
  let free : E →L[K] (u → K) := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)
  have hA : aK ∈ Metric.eball (0 : E) 1 := by
    have hn : ‖aK‖₊ < 1 := by
      exact_mod_cast (pi_norm_lt_iff zero_lt_one).mpr (fun j => by
        change ‖i (a j)‖ < 1
        rw [hi.norm_map_of_map_zero (map_zero i)]
        exact ha j)
    rw [Metric.mem_eball, edist_zero_right]
    change (↑‖aK‖₊ : ℝ≥0∞) < 1
    simpa only [ENNReal.coe_one] using (ENNReal.coe_lt_coe.mpr hn)
  have hg (j : c) : AnalyticAt K (g j) aK := by
    apply analyticOnNhd_eval_actual_integral_powerSeries (MvPowerSeries.map i (f j)) _ aK hA
    intro d
    rw [coeff_map]
    exact hint _
  have hF : AnalyticAt K F aK := AnalyticAt.pi hg
  let D := ContinuousLinearMap.pi fun j => fderiv K (g j) aK
  have hD : HasFDerivAt F D aK := hasFDerivAt_pi.mpr fun j => (hg j).differentiableAt.hasFDerivAt
  have hFzero : F aK = 0 := by
    funext j
    change fieldFormalEvaluation (MvPowerSeries.map i (f j)) (fun j => i (a j)) = 0
    rw [← fieldFormalEvaluation_agrees_with_integral_eval i hi.continuous a hEval, hzero, map_zero]
  let e := (eval₂Hom (φ := RingHom.id R) continuous_id hEval)
  let J : Matrix c c K := Matrix.of fun j k => i (e (pderiv (R := R) (Sum.inl k : c ⊕ u) (f j)))
  have hj : J.det ≠ 0 := by
    let φ := i.comp e
    let M : Matrix c c (MvPowerSeries (c ⊕ u) R) :=
      Matrix.of fun j k => pderiv (R := R) (Sum.inl k : c ⊕ u) (f j)
    have hJM : J = φ.mapMatrix M := rfl
    rw [hJM, ← RingHom.map_det]
    change i (e M.det) ≠ 0
    rw [show e M.det = eval₂ (RingHom.id R) a M.det from congrFun (coe_eval₂Hom continuous_id hEval) _]
    exact fun h => hminor (hi.injective (h.trans (map_zero i).symm))
  have hminorD (x : c → K) : D (Sum.elim x 0) = J.mulVec x := by
    funext j
    change fderiv K (g j) aK (Sum.elim x 0) = _
    rw [fderiv_integral_formal_evaluation_eq_jacobian i hi hint hball (f j) a ha]
    simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct, J, e, coe_eval₂Hom]
  obtain ⟨L, hL⟩ := joint_derivative_equiv_of_selected_minor D.toLinearMap J hj hminorD
  have hcoerce : (L : E →L[K] (c → K) × (u → K)) = D.prod free := by
    apply ContinuousLinearMap.ext
    intro x
    exact hL x
  have hPair : HasFDerivAt (fun z => (F z, free z)) (L : E →L[K] (c → K) × (u → K)) aK := by
    rw [hcoerce]
    exact hD.prodMk free.hasFDerivAt
  obtain ⟨chart, hchart, haChart, hfChart, hgChart⟩ :=
    exists_analytic_free_coordinate_chart_of_derivative F free aK hFzero L
      (hF.prod (free.analyticAt aK)) hPair
  exact ⟨chart, hchart, haChart, hfChart, hgChart, selected_minor_free_coordinate_dimension⟩

#print axioms exists_analytic_chart_at_integral_formal_zero

end LiftingCharZero.PadicFixedDeterminant
