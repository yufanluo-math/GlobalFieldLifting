module

public import IntegralPowerSeriesTranslation
public import UltrametricIntegralRing
public import UltrametricHenselBall

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

variable {σ K : Type*} [Fintype σ] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

def integralPoint (a : σ → ultrametricIntegralRing K) : σ → K := fun i => a i

/-- Evaluate the equations at integral points of the ambient fraction-field
space. A total function on the ambient space is convenient for the Hensel
fixed-point theorem, which only uses the values on the specified integral ball. -/
def evalIntegralEquations (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (x : σ → K) : σ → K := by
  classical
  exact if h : ∀ i, ‖x i‖ ≤ 1 then
    fun j => (eval₂ (RingHom.id (ultrametricIntegralRing K)) (fun i => ⟨x i, h i⟩) (F j) :
      ultrametricIntegralRing K)
  else 0

omit [CompleteSpace K] in
theorem evalIntegralEquations_at_integralPoint
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (j : σ) :
    evalIntegralEquations F (integralPoint a) j =
      (eval₂ (RingHom.id (ultrametricIntegralRing K)) a (F j) : ultrametricIntegralRing K) := by
  classical
  have h : ∀ i, ‖integralPoint a i‖ ≤ 1 := fun i => norm_integral_element K (a i)
  unfold evalIntegralEquations
  rw [dif_pos h]
  rfl

/-- The derivative supplied to Hensel is the matrix of degree-one coefficients
of the translated formal equations, acting on the ambient field. -/
def integralEquationsDerivative
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a) : (σ → K) →+ (σ → K) where
  toFun z j := ∑ i, (translatedLinearCoeff (S := ultrametricIntegralRing K) (F j) a ha i : K) * z i
  map_zero' := by ext j; simp
  map_add' z w := by ext j; simp [mul_add, Finset.sum_add_distrib]

omit [CompleteSpace K] in
theorem mem_integral_of_mem_closedBall {a : σ → ultrametricIntegralRing K} {x : σ → K}
    {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) (hx : x ∈ closedBall (integralPoint a) (r : ℝ)) :
    ∀ i, ‖x i‖ ≤ 1 := by
  have hx' : ‖x - integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hx
  intro i
  have hcoord : ‖x i - (a i : K)‖ ≤ r := (norm_le_pi_norm (x - integralPoint a) i).trans hx'
  calc
    ‖x i‖ = ‖(x i - (a i : K)) + a i‖ := by rw [sub_add_cancel]
    _ ≤ max ‖x i - (a i : K)‖ ‖(a i : K)‖ := IsUltrametricDist.isNonarchimedean_norm _ _
    _ ≤ 1 := max_le (hcoord.trans hr) (norm_integral_element K (a i))

/-- The concrete Taylor input of the ambient-field Hensel ball follows from
nonarchimedean power-series evaluation on the integral polydisc. -/
theorem integralEquations_taylor
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a)
    (r : ℝ≥0) (hr : (r : ℝ) < 1)
    (x : σ → K) (hx : x ∈ closedBall (integralPoint a) (r : ℝ))
    (y : σ → K) (hy : y ∈ closedBall (integralPoint a) (r : ℝ)) :
    ‖evalIntegralEquations F x - evalIntegralEquations F y -
      integralEquationsDerivative F a ha (x-y)‖ ≤ (r : ℝ) * ‖x-y‖ := by
  classical
  have hx' : ‖x - integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hx
  have hy' : ‖y - integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hy
  have hxi := mem_integral_of_mem_closedBall hr.le hx
  have hyi := mem_integral_of_mem_closedBall hr.le hy
  let X' : σ → ultrametricIntegralRing K := fun i => ⟨x i, hxi i⟩
  let Y' : σ → ultrametricIntegralRing K := fun i => ⟨y i, hyi i⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg r.coe_nonneg (norm_nonneg _))).mpr
  intro j
  have h := eval_integral_taylor_on_polydisc (norm_integral_element K) (F j) a X' Y' ha
    (r : ℝ) ‖x-y‖ r.coe_nonneg hr (norm_nonneg _)
    (fun i => (norm_le_pi_norm (x - integralPoint a) i).trans hx')
    (fun i => (norm_le_pi_norm (y - integralPoint a) i).trans hy')
    (fun i => norm_le_pi_norm (x-y) i)
  change ‖(evalIntegralEquations F x j - evalIntegralEquations F y j) -
    ∑ i, (translatedLinearCoeff (S := ultrametricIntegralRing K) (F j) a ha i : K) * (x i-y i)‖ ≤ _
  rw [evalIntegralEquations, dif_pos hxi, evalIntegralEquations, dif_pos hyi]
  have hcast := h
  change ‖((eval₂ _ X' (F j) - eval₂ _ Y' (F j) -
    ∑ i, translatedLinearCoeff (F j) a ha i * (X' i - Y' i) : ultrametricIntegralRing K) : K)‖ ≤ _ at hcast
  push_cast at hcast
  exact hcast

omit [CompleteSpace K] in
theorem isUltrametricPi : IsUltrametricDist (σ → K) := by
  constructor
  intro x y z
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr
  intro i
  have h := IsUltrametricDist.dist_triangle_max (x i) (y i) (z i)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
  exact h.trans (max_le_max (norm_le_pi_norm (x-y) i) (norm_le_pi_norm (y-z) i))

/-- Hensel correction for actual integral formal equations, with the derivative
computed by substitution. The inverse estimate is in the complete ambient
field so the determinant may be nonzero with norm strictly less than one. -/
theorem exists_unique_zero_for_integral_series_in_ball
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a)
    (r b : ℝ≥0) (hr : (r : ℝ) < 1) (Jinv : (σ → K) →+ (σ → K))
    (Jinv_left : Function.LeftInverse Jinv (integralEquationsDerivative F a ha))
    (Jinv_inj : Function.Injective Jinv)
    (invBound : ∀ z, ‖Jinv z‖ ≤ (b : ℝ) * ‖z‖)
    (baseBound : (b : ℝ) * ‖evalIntegralEquations F (integralPoint a)‖ ≤ r)
    (small : b * r < 1) :
    ∃! x : σ → K, x ∈ closedBall (integralPoint a) (r : ℝ) ∧ evalIntegralEquations F x = 0 := by
  let := isUltrametricPi (σ := σ) (K := K)
  exact exists_unique_zero_in_ultrametric_hensel_ball (evalIntegralEquations F) (integralPoint a)
    r b (integralEquationsDerivative F a ha) Jinv Jinv_left Jinv_inj invBound baseBound small
    (integralEquations_taylor F a ha r hr)

#print axioms evalIntegralEquations_at_integralPoint
#print axioms integralEquations_taylor
#print axioms exists_unique_zero_for_integral_series_in_ball

end LiftingCharZero.PadicFixedDeterminant
