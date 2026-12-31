module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Tactic.Abel

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Function Metric NNReal IsUltrametricDist

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [IsUltrametricDist E]

/-- Fixed-Jacobian Hensel correction in a complete ultrametric group.
The concrete two-point Taylor estimate and inverse norm control make
a ball stable and its Newton correction strictly contracting. -/
theorem exists_unique_zero_in_ultrametric_hensel_ball
    (f : E → E) (base : E) (r b : ℝ≥0) (J Jinv : E →+ E)
    (Jinv_left : Function.LeftInverse Jinv J) (Jinv_inj : Function.Injective Jinv)
    (invBound : ∀ z, ‖Jinv z‖ ≤ (b : ℝ) * ‖z‖)
    (baseBound : (b : ℝ) * ‖f base‖ ≤ r)
    (small : b * r < 1)
    (taylor : ∀ x ∈ closedBall base (r : ℝ), ∀ y ∈ closedBall base (r : ℝ),
      ‖f x - f y - J (x-y)‖ ≤ (r : ℝ) * ‖x-y‖) :
    ∃! x : E, x ∈ closedBall base (r : ℝ) ∧ f x = 0 := by
  let S := closedBall base (r : ℝ)
  let N (x : E) := x - Jinv (f x)
  have hdist {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
      dist (N x) (N y) ≤ ((b * r : ℝ≥0) : ℝ) * dist x y := by
    have hsub : N x - N y = -Jinv (f x - f y - J (x-y)) := by
      dsimp [N]
      rw [map_sub, map_sub, Jinv_left (x-y)]
      abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_neg, NNReal.coe_mul, mul_assoc]
    exact (invBound _).trans (mul_le_mul_of_nonneg_left (taylor x hx y hy) b.coe_nonneg)
  have hb : base ∈ S := mem_closedBall_self r.coe_nonneg
  have hdb : dist (N base) base ≤ r := by
    rw [dist_eq_norm]
    change ‖base - Jinv (f base) - base‖ ≤ r
    have he : base - Jinv (f base) - base = -Jinv (f base) := by abel
    rw [he, norm_neg]
    exact (invBound _).trans baseBound
  have hr {x : E} (hx : x ∈ S) : N x ∈ S := by
    apply (IsUltrametricDist.dist_triangle_max (N x) (N base) base).trans
    apply max_le _ hdb
    have hs : ((b * r : ℝ≥0) : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr small.le
    have hd : (1 : ℝ) * dist x base ≤ r := by
      rw [one_mul]
      exact hx
    exact (hdist hx hb).trans ((mul_le_mul_of_nonneg_right hs dist_nonneg).trans hd)
  let step : S → S := fun x => ⟨N x.1, hr x.2⟩
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let : Nonempty S := ⟨⟨base, hb⟩⟩
  have hstep : ContractingWith (b*r) step := by
    refine ⟨small, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact hdist x.2 y.2
  let x := ContractingWith.fixedPoint step hstep
  have hx := hstep.fixedPoint_isFixedPt
  have hfx : f x.1 = 0 := by
    apply Jinv_inj
    rw [map_zero]
    have he : x.1 - Jinv (f x.1) = x.1 := congrArg Subtype.val hx
    exact sub_eq_self.mp he
  refine ⟨x.1, ⟨x.2, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  let yS : S := ⟨y, hy⟩
  have hyFix : IsFixedPt step yS := by
    apply Subtype.ext
    change y - Jinv (f y) = y
    rw [hfy, map_zero, sub_zero]
  exact congrArg Subtype.val (hstep.fixedPoint_unique hyFix)

/-- When the selected Jacobian determinant varies by less than its
initial norm on the ball, the corrected root keeps that same norm. -/
theorem exists_zero_preserving_jacobian_norm {K : Type*}
    [NormedAddCommGroup K] [IsUltrametricDist K]
    (f : E → E) (D : E → K) (base : E) (r b : ℝ≥0) (J Jinv : E →+ E)
    (Jinv_left : Function.LeftInverse Jinv J) (Jinv_inj : Function.Injective Jinv)
    (invBound : ∀ z, ‖Jinv z‖ ≤ (b : ℝ) * ‖z‖)
    (baseBound : (b : ℝ) * ‖f base‖ ≤ r)
    (small : b * r < 1)
    (taylor : ∀ x ∈ closedBall base (r : ℝ), ∀ y ∈ closedBall base (r : ℝ),
      ‖f x - f y - J (x-y)‖ ≤ (r : ℝ) * ‖x-y‖)
    (variation : ∀ x ∈ closedBall base (r : ℝ), ‖D x - D base‖ < ‖D base‖) :
    ∃ x : E, x ∈ closedBall base (r : ℝ) ∧ f x = 0 ∧ ‖D x‖ = ‖D base‖ ∧ D x ≠ 0 := by
  obtain ⟨x, ⟨hx, hf⟩, _⟩ := exists_unique_zero_in_ultrametric_hensel_ball f base r b J Jinv
    Jinv_left Jinv_inj invBound baseBound small taylor
  have hv := variation x hx
  have hv' : dist (D x) (D base) < dist (D base) 0 := by
    rwa [dist_eq_norm, dist_zero_right]
  have he := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (D x) (D base) 0 hv'.ne
  rw [max_eq_right hv'.le, dist_zero_right, dist_zero_right] at he
  have hn : D x ≠ 0 := by
    intro h
    rw [h, norm_zero, eq_comm, norm_eq_zero] at he
    rw [he, norm_zero] at hv
    exact (not_lt_of_ge (norm_nonneg _)) hv
  exact ⟨x, hx, hf, he, hn⟩

#print axioms exists_unique_zero_in_ultrametric_hensel_ball
#print axioms exists_zero_preserving_jacobian_norm

end LiftingCharZero.PadicFixedDeterminant
