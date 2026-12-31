module

public import Mathlib

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Metric Topology

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- The norm-at-most-one valuation subring of a nonarchimedean normed field. -/
def ultrametricIntegralRing433 : Subring K where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' hx hy := (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le hx hy)
  neg_mem' hx := by simpa using hx
  mul_mem' hx hy := (norm_mul_le _ _).trans
    ((mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_integral_element433 (x : ultrametricIntegralRing433 K) : ‖x‖ ≤ 1 := x.2

instance [CompleteSpace K] : CompleteSpace (ultrametricIntegralRing433 K) := by
  have hc : IsClosed (ultrametricIntegralRing433 K : Set K) :=
    isClosed_le continuous_norm continuous_const
  exact hc.isComplete.completeSpace_coe

private def integralOpenBallSubmodule433 (r : ℝ) (hr : 0 < r) :
    Submodule (ultrametricIntegralRing433 K) (ultrametricIntegralRing433 K) where
  carrier := {x | ‖x‖ < r}
  zero_mem' := by simpa using hr
  add_mem' hx hy := (IsUltrametricDist.isNonarchimedean_norm _ _).trans_lt (max_lt hx hy)
  smul_mem' c x hx := by
    change ‖c * x‖ < r
    apply (norm_mul_le _ _).trans_lt
    exact ((mul_le_mul_of_nonneg_right (norm_integral_element433 K c) (norm_nonneg _)).trans_eq
      (one_mul _)).trans_lt hx

instance : IsLinearTopology (ultrametricIntegralRing433 K) (ultrametricIntegralRing433 K) := by
  let M := ultrametricIntegralRing433 K
  have h : (𝓝 (0 : M)).HasBasis (fun r : {r : ℝ // 0 < r} => True)
      (fun r => ((integralOpenBallSubmodule433 K r.1 r.2 : Submodule M M) : Set M)) := by
    apply (Metric.nhds_basis_ball (x := (0 : M))).to_hasBasis
    · intro r hr
      refine ⟨⟨r, hr⟩, trivial, ?_⟩
      intro x hx
      change ‖x‖ < r at hx
      simpa [dist_eq_norm] using hx
    · intro r _
      refine ⟨r.1, r.2, ?_⟩
      intro x hx
      change ‖x‖ < r.1
      simpa [dist_eq_norm] using hx
  exact IsLinearTopology.mk_of_hasBasis M h

instance : IsLinearTopology (ultrametricIntegralRing433 K)ᵐᵒᵖ (ultrametricIntegralRing433 K) :=
  (IsCentralScalar.isLinearTopology_iff (ultrametricIntegralRing433 K)).2 inferInstance

#print axioms ultrametricIntegralRing433
#print axioms norm_integral_element433

end LiftingCharZero.PadicFixedDeterminant
