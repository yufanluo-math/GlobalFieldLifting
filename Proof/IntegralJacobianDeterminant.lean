module

public import IntegralSeriesHensel
public import IntegralJacobianVariation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

private theorem norm_prod_sub_bound_on_unit_ball {α S : Type*} [NormedCommRing S]
    [NormOneClass S] [IsUltrametricDist S] (s : Finset α) (f g : α → S) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ D) : ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have he : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) := by ring
    rw [he]
    have hs j (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have hprod : ‖∏ j ∈ s, f j‖ ≤ 1 := by
      exact (Finset.norm_prod_le _ _).trans
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hf j (hs j hj)))
    have hleft : ‖(f i - g i) * (∏ j ∈ s, f j)‖ ≤ D :=
      (norm_mul_le _ _).trans ((mul_le_mul (hfg i (Finset.mem_insert_self ..)) hprod (norm_nonneg _) hD).trans_eq (mul_one _))
    have hright : ‖g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ ≤ D :=
      (norm_mul_le _ _).trans ((mul_le_mul (hg i (Finset.mem_insert_self ..))
        (ih (fun j hj => hf j (hs j hj)) (fun j hj => hg j (hs j hj)) (fun j hj => hfg j (hs j hj)))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans (max_le hleft hright)

/-- The determinant is 1-Lipschitz on integral matrices in the entrywise
maximum norm. This keeps the selected minor nonzero during correction. -/
theorem integralMatrix_det_sub_bound {σ S : Type*} [Fintype σ] [DecidableEq σ] [NormedCommRing S]
    [NormOneClass S] [IsUltrametricDist S] (normIntegral : ∀ z : S, ‖z‖ ≤ 1)
    (A B : Matrix σ σ S) (D : ℝ) (hD : 0 ≤ D) (hAB : ∀ i j, ‖A i j - B i j‖ ≤ D) :
    ‖A.det - B.det‖ ≤ D := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  apply norm_sum_le_bound_of_ultrametric _ _ D hD
  intro p _
  rw [← mul_sub]
  apply (norm_mul_le _ _).trans
  exact (mul_le_mul (normIntegral _) (norm_prod_sub_bound_on_unit_ball Finset.univ
    (fun j => A (p j) j) (fun j => B (p j) j) D hD (fun _ _ => normIntegral _)
    (fun _ _ => normIntegral _) (fun j _ => hAB (p j) j)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

variable {σ K : Type*} [Fintype σ] [DecidableEq σ] [NontriviallyNormedField K]
variable [IsUltrametricDist K] [CompleteSpace K]

/-- The actual selected Jacobian matrix of the formal equations on their
open unit polydisc. -/
def integralEquationsJacobian (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a) : Matrix σ σ (ultrametricIntegralRing K) :=
  fun j i => translatedLinearCoeff (F j) a ha i

/-- The chosen integral Jacobian determinant varies by at most the radius. -/
theorem integralEquationsJacobian_det_sub_bound
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a x : σ → ultrametricIntegralRing K) (ha : HasEval a) (hx : HasEval x)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hxa : ∀ j, ‖x j - a j‖ ≤ r) :
    ‖(integralEquationsJacobian F x hx).det - (integralEquationsJacobian F a ha).det‖ ≤ r := by
  let : NormMulClass (ultrametricIntegralRing K) := ⟨fun x y => (norm_mul (x : K) (y : K))⟩
  apply integralMatrix_det_sub_bound (norm_integral_element K) _ _ r hr
  intro j i
  apply translatedLinearCoeff_sub_bound (norm_integral_element K) (F j) a x ha hx i r hr hr1 hxa
  intro hpos
  obtain ⟨t, hnorm, ht⟩ := NormedField.exists_norm_lt K hpos
  exact ⟨⟨t, ht.le.trans hr1.le⟩, hnorm, ht.le⟩

#print axioms integralMatrix_det_sub_bound
#print axioms integralEquationsJacobian_det_sub_bound

end LiftingCharZero.PadicFixedDeterminant
