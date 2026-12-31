module

public import IntegralPowerSeriesTranslation
public import UltrametricIntegralRing

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {σ S : Type*} [Fintype σ] [NormedCommRing S] [NormOneClass S] [NormMulClass S]
variable [IsUltrametricDist S] [CompleteSpace S] [IsLinearTopology S S] [IsLinearTopology Sᵐᵒᵖ S]

/-- On a small closed integral polydisc the actual translated linear
coefficients of an integral formal series vary by at most the radius.
Testing along a nonzero coordinate step inside that ball identifies the
variation directly from the two Taylor estimates. -/
theorem translatedLinearCoeff_sub_bound
    (normIntegral : ∀ z : S, ‖z‖ ≤ 1) (f : MvPowerSeries σ S)
    (a x : σ → S) (ha : HasEval a) (hx : HasEval x) (i : σ)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hxa : ∀ j, ‖x j - a j‖ ≤ r)
    (smallStep : 0 < r → ∃ h : S, 0 < ‖h‖ ∧ ‖h‖ ≤ r) :
    ‖translatedLinearCoeff f x hx i - translatedLinearCoeff f a ha i‖ ≤ r := by
  classical
  by_cases hzero : r = 0
  · have heq : x = a := by
      funext j
      exact sub_eq_zero.mp ((norm_eq_zero.mp (le_antisymm (hzero ▸ hxa j) (norm_nonneg _))))
    subst x
    simpa using hr
  obtain ⟨h, hpos, hl⟩ := smallStep (lt_of_le_of_ne hr (Ne.symm hzero))
  let δ (j : σ) := if j = i then h else 0
  let z := x + δ
  have hdiff (j : σ) : z j - x j = δ j := by simp [z]
  have hδ (j : σ) : ‖δ j‖ ≤ ‖h‖ := by by_cases hj : j = i <;> simp [δ, hj]
  have hzx (j : σ) : ‖z j - x j‖ ≤ r := by rw [hdiff]; exact (hδ j).trans hl
  have hza (j : σ) : ‖z j - a j‖ ≤ r := by
    have he : z j - a j = (z j - x j) + (x j - a j) := by abel
    rw [he]
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le (hzx j) (hxa j))
  have hsum (c : σ → S) (hc : HasEval c) :
      (∑ j, translatedLinearCoeff f c hc j * (z j - x j)) = translatedLinearCoeff f c hc i * h := by
    simp [hdiff, δ, mul_ite, Finset.sum_ite_eq']
  have hxErr := eval_integral_taylor_on_polydisc normIntegral f x z x hx r ‖h‖ hr hr1
    (norm_nonneg _) hzx (fun _ => by simpa using hr) (fun j => hdiff j ▸ hδ j)
  have haErr := eval_integral_taylor_on_polydisc normIntegral f a z x ha r ‖h‖ hr hr1
    (norm_nonneg _) hza hxa (fun j => hdiff j ▸ hδ j)
  rw [hsum x hx] at hxErr
  rw [hsum a ha] at haErr
  let d := eval₂ (RingHom.id S) z f - eval₂ (RingHom.id S) x f
  let P := translatedLinearCoeff f x hx i
  let Q := translatedLinearCoeff f a ha i
  have ht : ‖(P - Q) * h‖ ≤ r * ‖h‖ := by
    have he : (P-Q)*h = (d-Q*h) + -(d-P*h) := by ring
    rw [he]
    have hneg : ‖-(d-P*h)‖ ≤ r * ‖h‖ := by rw [norm_neg]; exact hxErr
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le haErr hneg)
  rw [norm_mul] at ht
  exact le_of_mul_le_mul_right ht hpos

#print axioms translatedLinearCoeff_sub_bound

end LiftingCharZero.PadicFixedDeterminant
