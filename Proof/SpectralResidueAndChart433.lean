module

public import WittArcCoefficientTransfer433
public import UltrametricIntegralAnalyticChart433
public import UltrametricIntegralLocalRing

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "O" => ultrametricIntegralRing433 K

/-- The actual spectral residue map is continuous into the discrete
residue field because its kernel is the open unit ball. -/
theorem spectral_residue_continuous433
    [TopologicalSpace (IsLocalRing.ResidueField O)] [DiscreteTopology (IsLocalRing.ResidueField O)] :
    Continuous (IsLocalRing.residue O) := by
  apply continuous_of_continuousAt_zero (IsLocalRing.residue O).toAddMonoidHom
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [Metric.ball_mem_nhds (0 : O) (show (0 : ℝ) < 1 from zero_lt_one)] with z hz
  rw [map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact (mem_integral_maximalIdeal_iff_norm_lt_one z).mpr
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz)

variable {R c u : Type*} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
  [Fintype c] [DecidableEq c] [Fintype u] [CompleteSpace K]

/-- The analytic graph of exactly the given formal equation functions
over the actual coefficient field. -/
def HasSelectedFormalAnalyticChart433 (inc : R →+* O)
    (f : c → MvPowerSeries (c ⊕ u) R) (a : (c ⊕ u) → O) : Prop :=
  let aK : (c ⊕ u) → K := fun j => (a j : K)
  let F (z : (c ⊕ u) → K) (j : c) := fieldFormalEvaluation
    (MvPowerSeries.map ((ultrametricIntegralRing433 K).subtype.comp inc) (f j)) z
  let free (z : (c ⊕ u) → K) (j : u) := z (Sum.inr j)
  ∃ chart : (u → K) → ((c ⊕ u) → K),
    AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
      (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
      (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z)

/-- Pull back the analytic chart of the mapped equations to the actual
coefficient-mapped evaluation functions of the original equations. -/
theorem selected_formal_analytic_chart_of_nonzero_minor433 (inc : R →+* O)
    (hinc : Continuous inc) (f : c → MvPowerSeries (c ⊕ u) R) (a : (c ⊕ u) → O)
    (ha : ∀ j, ‖a j‖ < 1) (hzero : ∀ j, eval₂ inc a (f j) = 0)
    (hminor : eval₂ inc a (formalSelectedJacobianDet f) ≠ 0) :
    HasSelectedFormalAnalyticChart433 inc f a := by
  let fO (j : c) := MvPowerSeries.map inc (f j)
  have hEval : HasEval a := hasEval_of_norm_lt_one a ha
  have hchange (g : MvPowerSeries (c ⊕ u) R) :
      eval₂ (RingHom.id O) a (MvPowerSeries.map inc g) = eval₂ inc a g := by
    rw [eval₂_map_source433 inc (RingHom.id O) hinc continuous_id a hEval g, RingHom.id_comp]
  have hzeroO : ∀ j, eval₂ (RingHom.id O) a (fO j) = 0 :=
    fun j => (hchange _).trans (hzero j)
  have hminorO : eval₂ (RingHom.id O) a (formalSelectedJacobianDet fO) ≠ 0 := by
    rw [← map_formalSelectedJacobianDet433, hchange]
    exact hminor
  obtain ⟨chart, hc, hpoint, hparam, hzero', _⟩ :=
    exists_analytic_chart_at_valuation_ring_formal_zero fO a ha hzeroO hminorO
  exact ⟨chart, hc, hpoint, by simpa only [fO, MvPowerSeries.map_map] using hparam,
    by simpa only [fO, MvPowerSeries.map_map] using hzero'⟩

#print axioms spectral_residue_continuous433
#print axioms selected_formal_analytic_chart_of_nonzero_minor433

end LiftingCharZero.PadicFixedDeterminant
