module

public import ActualFormalAnalyticChart433
public import UltrametricIntegralRing433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

set_option maxHeartbeats 2700000

variable {K c u : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [Fintype c] [DecidableEq c] [Fintype u]

local notation "O" => ultrametricIntegralRing433 K

/-- The actual valuation subring of a complete nonarchimedean field supplies
the coefficient embedding, convergence and norm conditions for the analytic
chart of an integral formal solution. -/
theorem exists_analytic_chart_at_valuation_ring_formal_zero
    (f : c → MvPowerSeries (c ⊕ u) O) (a : (c ⊕ u) → O)
    (ha : ∀ j, ‖a j‖ < 1)
    (hzero : ∀ j, eval₂ (RingHom.id O) a (f j) = 0)
    (hminor : eval₂ (RingHom.id O) a
      (Matrix.of fun j k => pderiv O (Sum.inl k : c ⊕ u) (f j)).det ≠ 0) :
    let aK : (c ⊕ u) → K := fun j => (a j : K)
    let F (z : (c ⊕ u) → K) (j : c) :=
      fieldFormalEvaluation (MvPowerSeries.map (ultrametricIntegralRing433 K).subtype (f j)) z
    let free (z : (c ⊕ u) → K) (j : u) := z (Sum.inr j)
    ∃ chart : (u → K) → ((c ⊕ u) → K),
      AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
      (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
      (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z) ∧
      Fintype.card (c ⊕ u) - Fintype.card c = Fintype.card u := by
  have hEval : HasEval a := by
    refine ⟨fun j => ?_, ?_⟩
    · apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (norm_pow_le _)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ha j))
    · rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
  exact exists_analytic_chart_at_integral_formal_zero
    (ultrametricIntegralRing433 K).subtype isometry_subtype_coe
    (norm_integral_element433 K) (fun x hx => ⟨⟨x, hx.le⟩, rfl⟩) f a ha hEval hzero hminor

#print axioms exists_analytic_chart_at_valuation_ring_formal_zero

end LiftingCharZero.PadicFixedDeterminant
