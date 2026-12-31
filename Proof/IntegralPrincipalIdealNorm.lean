module

public import UltrametricIntegralLocalRing
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
local notation "O" => ultrametricIntegralRing K

/-- Principal ideals of the norm-at-most-one subring are exactly closed
balls at the norm of the generator. -/
theorem mem_integral_span_singleton_iff_norm_le (π a : O) :
    a ∈ Ideal.span ({π} : Set O) ↔ ‖a‖ ≤ ‖π‖ := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
    rw [hz]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left (norm_integral_element K z) (norm_nonneg _)).trans_eq (mul_one _))
  · intro h
    by_cases hp : π = 0
    · have ha : a = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hp] using h) (norm_nonneg _))
      exact ha ▸ (Ideal.span ({π} : Set O)).zero_mem
    · have hp' : (π : K) ≠ 0 := fun h0 => hp (Subtype.ext h0)
      have ha : ‖(a : K) / (π : K)‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_one (norm_pos_iff.mpr hp')).mpr h
      apply Ideal.mem_span_singleton.mpr
      refine ⟨⟨(a : K) / (π : K), ha⟩, ?_⟩
      apply Subtype.ext
      change (a : K) = (π : K) * ((a : K) / (π : K))
      rw [mul_comm, div_mul_cancel₀ _ hp']

/-- A perturbation within the principal ball keeps a point in that
principal ideal. -/
theorem mem_integral_span_singleton_of_sub_bound (π a b : O)
    (ha : a ∈ Ideal.span ({π} : Set O)) (hsub : ‖b - a‖ ≤ ‖π‖) :
    b ∈ Ideal.span ({π} : Set O) := by
  rw [mem_integral_span_singleton_iff_norm_le] at ha ⊢
  conv_lhs => rw [← sub_add_cancel b a]
  exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le hsub ha)

#print axioms mem_integral_span_singleton_iff_norm_le
#print axioms mem_integral_span_singleton_of_sub_bound

end LiftingCharZero.PadicFixedDeterminant
