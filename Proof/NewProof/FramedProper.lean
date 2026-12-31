module

public import NewProof.FramedPoint

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compactness of the actual coefficient ring and properness of its field
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing LiftingCharZero.PadicFixedDeterminant

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
local notation "O" => ultrametricIntegralRing433 K

theorem proper_of_compact (hc : CompactSpace O) : ProperSpace K := by
  have hc' : IsCompact (O : Set K) := isCompact_iff_compactSpace.mpr hc
  constructor
  intro x r
  obtain ⟨a,ha⟩ := NormedField.exists_lt_norm K (max r 1)
  have ha₀ : 0 < ‖a‖ := (lt_of_lt_of_le zero_lt_one (le_max_right r 1)).trans ha
  have hm : Continuous (fun y : K => y*a + x) :=
    (continuous_id.mul continuous_const).add continuous_const
  refine (hc'.image hm).of_isClosed_subset Metric.isClosed_closedBall ?_
  intro y hy
  refine ⟨(y-x)/a,?_,by dsimp only; rw [div_mul_cancel₀ _ (norm_pos_iff.mp ha₀),sub_add_cancel]⟩
  change ‖(y-x)/a‖ ≤ 1
  rw [norm_div,div_le_one ha₀,← dist_eq_norm]
  exact (Metric.mem_closedBall.mp hy).trans ((le_max_left r 1).trans ha.le)

theorem compact_proper [IsNoetherianRing (ultrametricIntegralRing433 K)]
    [Finite (ResidueField (ultrametricIntegralRing433 K))]
    [IsAdicComplete (maximalIdeal (ultrametricIntegralRing433 K)) (ultrametricIntegralRing433 K)]
    (hi : IsAdic (maximalIdeal O)) : CompactSpace O ∧ ProperSpace K := by
  have hc : CompactSpace O := compactSpace_of_complete_adic_finite_quotients433 _ hi
    fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  exact ⟨hc,proper_of_compact K hc⟩

#print axioms compact_proper
end NewProof.Framed
