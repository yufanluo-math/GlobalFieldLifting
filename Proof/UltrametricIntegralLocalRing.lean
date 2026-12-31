module

public import UltrametricIntegralRing
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
local notation "O" => ultrametricIntegralRing K

/-- Units of the norm-at-most-one subring are exactly the norm-one elements. -/
theorem isUnit_iff_norm_integral_eq_one (u : O) : IsUnit u ↔ ‖u‖ = 1 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have he : ‖u‖ * ‖v‖ = 1 := by
      change ‖(u : K)‖ * ‖(v : K)‖ = 1
      rw [← norm_mul]
      change ‖u * v‖ = 1
      rw [hv, norm_one]
    apply le_antisymm (norm_integral_element K u)
    calc
      1 = ‖u‖ * ‖v‖ := he.symm
      _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left (norm_integral_element K v) (norm_nonneg _)
      _ = ‖u‖ := mul_one _
  · intro hu
    have hn : (u : K) ≠ 0 := by
      apply norm_pos_iff.mp
      change 0 < ‖u‖
      rw [hu]
      exact zero_lt_one
    have hv : ‖(u : K)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      change ‖u‖⁻¹ ≤ 1
      simp [hu]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(u : K)⁻¹, hv⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩

instance : IsLocalRing O := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  have alt : ‖a‖ < 1 := lt_of_le_of_ne (norm_integral_element K a)
    (mt (isUnit_iff_norm_integral_eq_one a).mpr ha)
  have blt : ‖b‖ < 1 := lt_of_le_of_ne (norm_integral_element K b)
    (mt (isUnit_iff_norm_integral_eq_one b).mpr hb)
  exact mt (isUnit_iff_norm_integral_eq_one (a + b)).mp
    ((IsUltrametricDist.isNonarchimedean_norm a b).trans_lt (max_lt alt blt)).ne

/-- The maximal ideal is the open unit ball. -/
theorem mem_integral_maximalIdeal_iff_norm_lt_one (u : O) :
    u ∈ IsLocalRing.maximalIdeal O ↔ ‖u‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_integral_eq_one]
  exact ⟨lt_of_le_of_ne (norm_integral_element K u), ne_of_lt⟩

#print axioms isUnit_iff_norm_integral_eq_one
#print axioms mem_integral_maximalIdeal_iff_norm_lt_one

end LiftingCharZero.PadicFixedDeterminant
