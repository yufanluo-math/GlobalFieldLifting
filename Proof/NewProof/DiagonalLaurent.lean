module

public import NewProof.DiagonalTopology
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuity of the inclusion into the valued Laurent series field
-/
noncomputable section
namespace NewProof.Diagonal
open PowerSeries LaurentSeries Filter Topology WithZero MonoidWithZeroHom.ValueGroup₀
open scoped PowerSeries.WithPiTopology

variable {k : Type*} [Field k] [TopologicalSpace k] [DiscreteTopology k]

theorem continuous_laurent :
    Continuous (algebraMap k⟦X⟧ k⸨X⸩) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply (series_adic.hasBasis_nhds_zero.tendsto_left_iff).mpr
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  let d := (-(log (embedding γ.val)) + 1).toNat
  have hd : exp (-(d : ℤ)) < embedding γ.val := by
    rw [← lt_log_iff_exp_lt (by simp)]
    unfold d
    omega
  refine ⟨d, trivial, fun f hf => hγ ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, LaurentSeries.coe_algebraMap]
  apply lt_of_le_of_lt _ hd
  apply (intValuation_le_iff_coeff_lt_eq_zero k f).mpr
  apply X_pow_dvd_iff.mp
  exact Ideal.mem_span_singleton.mp (by rwa [← Ideal.span_singleton_pow])

#print axioms continuous_laurent
end NewProof.Diagonal
