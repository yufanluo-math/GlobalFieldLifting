module

public import IntegralPrincipalIdealNorm
public import UltrametricIntegralLocalRing
public import Mathlib.RingTheory.AdicCompletion.Topology

@[expose] public section


noncomputable section

open scoped Topology
open Filter

namespace LiftingCharZero.PadicFixedDeterminant

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

local notation "O" => ultrametricIntegralRing433 E
local notation "m" => IsLocalRing.maximalIdeal (ultrametricIntegralRing433 E)

/-- A nonzero generator of the actual unit ball's maximal ideal identifies
its ideal powers with explicit norm balls. -/
theorem spectralUnitBall_isAdic_of_maximalIdeal_span433 (π : O) (hπ0 : π ≠ 0)
    (hπ : m = Ideal.span ({π} : Set O)) : IsAdic m := by
  have hπm : π ∈ m := hπ.symm ▸ Ideal.mem_span_singleton_self π
  have hπpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ0
  have hπsmall : ‖π‖ < 1 := (mem_integral_maximalIdeal_iff_norm_lt_one π).mp hπm
  have hballs (n : ℕ) : ((m ^ n : Ideal O) : Set O) = Metric.closedBall 0 (‖π‖ ^ n) := by
    ext a
    change a ∈ m ^ n ↔ dist a 0 ≤ ‖π‖ ^ n
    rw [hπ, Ideal.span_singleton_pow, mem_integral_span_singleton_iff_norm_le, dist_zero_right]
    change ‖(a : E)‖ ≤ ‖(π : E) ^ n‖ ↔ ‖(a : E)‖ ≤ ‖(π : E)‖ ^ n
    rw [norm_pow]
  rw [isAdic_iff]
  constructor
  · intro n
    rw [hballs]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ hπpos.ne')
  · intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
    have ht : Tendsto (fun n : ℕ => ‖π‖ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hπpos.le hπsmall
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hN0 := hN N le_rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (pow_pos hπpos _)] at hN0
    refine ⟨N, ?_⟩
    rw [hballs]
    exact (Metric.closedBall_subset_ball hN0).trans hεs

/-- In a complete field, the actual unit ball is complete for the adic
topology of a principal nonzero maximal ideal. -/
theorem spectralUnitBall_isAdicComplete_of_maximalIdeal_span433 [CompleteSpace E] (π : O)
    (hπ0 : π ≠ 0) (hπ : m = Ideal.span ({π} : Set O)) : IsAdicComplete m O :=
  (spectralUnitBall_isAdic_of_maximalIdeal_span433 π hπ0 hπ).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

#print axioms spectralUnitBall_isAdic_of_maximalIdeal_span433
#print axioms spectralUnitBall_isAdicComplete_of_maximalIdeal_span433

end LiftingCharZero.PadicFixedDeterminant
