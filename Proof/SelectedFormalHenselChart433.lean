module

public import IntegralJacobianDeterminant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import FormalJacobianTranslation
public import UltrametricIntegralLocalRing
public import UltrametricIntegralAnalyticChart433

@[expose] public section


noncomputable section

/-! ## Jacobian inverse and correction -/
open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal Matrix

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000

variable {σ K : Type*} [Fintype σ] [DecidableEq σ]

section Inverse

variable [NormedField K] [IsUltrametricDist K]

private theorem norm_typed_adjugate_mulVec_le
    (A : Matrix σ σ (ultrametricIntegralRing K)) (z : σ → K) :
    ‖A.adjugate.map (ultrametricIntegralRing K).subtype *ᵥ z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖∑ i, (A.adjugate j i : K) * z i‖ ≤ ‖z‖
  apply norm_sum_le_bound_of_ultrametric _ _ _ (norm_nonneg _)
  intro i _
  calc
    ‖(A.adjugate j i : K) * z i‖ = ‖(A.adjugate j i : K)‖ * ‖z i‖ := norm_mul _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul (norm_integral_element K _) (norm_le_pi_norm z i) (norm_nonneg _) zero_le_one
    _ = ‖z‖ := one_mul _

/-- The ambient Jacobian inverse has norm at most the inverse norm of
its determinant. The adjugate entries are integral. -/
theorem integralMatrix_inv_mulVec_bound
    (A : Matrix σ σ (ultrametricIntegralRing K)) (z : σ → K) :
    ‖(A.map (ultrametricIntegralRing K).subtype)⁻¹ *ᵥ z‖ ≤ ‖A.det‖⁻¹ * ‖z‖ := by
  let ι := (ultrametricIntegralRing K).subtype
  change ‖(ι.mapMatrix A)⁻¹ *ᵥ z‖ ≤ _
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec, ← ι.map_det, ← ι.map_adjugate]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))).mpr
  intro i
  change ‖(ι A.det)⁻¹ * (A.adjugate.map ι *ᵥ z) i‖ ≤ ‖A.det‖⁻¹ * ‖z‖
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ i).trans (norm_typed_adjugate_mulVec_le A z))
    (inv_nonneg.mpr (norm_nonneg _))

end Inverse

section Hensel

variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A nonvanishing integral Jacobian determinant, the actual equations at
an approximate root, and the two norm comparisons imply a corrected root.
The root retains the determinant norm of the approximate root. -/
theorem exists_zero_for_integral_series_preserving_jacobian
    (F : σ → MvPowerSeries σ (ultrametricIntegralRing K))
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a)
    (haSmall : ∀ i, ‖a i‖ < 1) (r : ℝ≥0)
    (hrad : (r : ℝ) < ‖(integralEquationsJacobian F a ha).det‖)
    (hdepth : ‖evalIntegralEquations F (integralPoint a)‖ ≤
      (r : ℝ) * ‖(integralEquationsJacobian F a ha).det‖) :
    ∃ (x : σ → ultrametricIntegralRing K) (hx : HasEval x),
      integralPoint x ∈ closedBall (integralPoint a) (r : ℝ) ∧
      (∀ j, eval₂ (RingHom.id (ultrametricIntegralRing K)) x (F j) = 0) ∧
      ‖(integralEquationsJacobian (K := K) F x hx).det‖ = ‖(integralEquationsJacobian F a ha).det‖ ∧
      (integralEquationsJacobian (K := K) F x hx).det ≠ (0 : ultrametricIntegralRing K) := by
  let A := integralEquationsJacobian F a ha
  let ι := (ultrametricIntegralRing K).subtype
  let B := A.map ι
  have hrad' : (r : ℝ) < 1 := hrad.trans_le (norm_integral_element K A.det)
  have hpos : 0 < ‖A.det‖ := r.coe_nonneg.trans_lt hrad
  have hB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    change (ι.mapMatrix A).det ≠ 0
    rw [← ι.map_det]
    intro h
    exact (norm_pos_iff.mp hpos) (Subtype.ext h)
  let b : ℝ≥0 := ⟨‖A.det‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
  let Jinv := (mulVecLin B⁻¹).toAddMonoidHom
  have hleft : Function.LeftInverse Jinv (integralEquationsDerivative F a ha) := by
    intro z
    change B⁻¹ *ᵥ (B *ᵥ z) = z
    rw [mulVec_mulVec, nonsing_inv_mul B hB, one_mulVec]
  have hright : Function.LeftInverse (integralEquationsDerivative F a ha) Jinv := by
    intro z
    change B *ᵥ (B⁻¹ *ᵥ z) = z
    rw [mulVec_mulVec, mul_nonsing_inv B hB, one_mulVec]
  have hbase : (b : ℝ) * ‖evalIntegralEquations F (integralPoint a)‖ ≤ r := by
    change ‖A.det‖⁻¹ * ‖evalIntegralEquations F (integralPoint a)‖ ≤ r
    calc
      _ ≤ ‖A.det‖⁻¹ * ((r : ℝ) * ‖A.det‖) := mul_le_mul_of_nonneg_left hdepth (inv_nonneg.mpr hpos.le)
      _ = r := by rw [← mul_left_comm (r : ℝ), inv_mul_cancel₀ hpos.ne', mul_one]
  have hcontract : b * r < 1 := by
    apply NNReal.coe_lt_coe.mp
    change ‖A.det‖⁻¹ * (r : ℝ) < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one hpos).mpr hrad
  obtain ⟨x, ⟨hx, hfx⟩, _⟩ := exists_unique_zero_for_integral_series_in_ball F a ha r b hrad'
    Jinv hleft hright.injective (integralMatrix_inv_mulVec_bound A) hbase hcontract
  have hxi := mem_integral_of_mem_closedBall hrad'.le hx
  let y : σ → ultrametricIntegralRing K := fun i => ⟨x i, hxi i⟩
  have hyx : integralPoint y = x := rfl
  have hxy : ∀ i, ‖y i - a i‖ ≤ (r : ℝ) := by
    have hdist : ‖x-integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hx
    exact fun i => (norm_le_pi_norm (x-integralPoint a) i).trans hdist
  have hySmall (i : σ) : ‖y i‖ < 1 := by
    calc
      ‖y i‖ = ‖(y i - a i) + a i‖ := by rw [sub_add_cancel]
      _ ≤ max ‖y i-a i‖ ‖a i‖ := IsUltrametricDist.isNonarchimedean_norm _ _
      _ < 1 := max_lt ((hxy i).trans_lt hrad') (haSmall i)
  let hyEval := hasEval_of_norm_lt_one y hySmall
  have hnorm := integralEquationsJacobian_det_sub_bound F a y ha hyEval (r : ℝ) r.coe_nonneg hrad' hxy
  let Δ := (integralEquationsJacobian F y hyEval).det
  have hdist : dist Δ A.det < dist A.det 0 := by
    rw [dist_eq_norm, dist_zero_right]
    exact hnorm.trans_lt hrad
  have hΔ := IsUltrametricDist.dist_eq_max_of_dist_ne_dist Δ A.det 0 hdist.ne
  rw [max_eq_right hdist.le, dist_zero_right, dist_zero_right] at hΔ
  refine ⟨y, hyEval, hyx ▸ hx, ?_, hΔ, norm_pos_iff.mp (hΔ.symm ▸ hpos)⟩
  intro j
  apply Subtype.ext
  change ((eval₂ (RingHom.id (ultrametricIntegralRing K)) y (F j) :
    ultrametricIntegralRing K) : K) = 0
  rw [← evalIntegralEquations_at_integralPoint F y j, hyx, hfx]
  rfl

end Hensel

#print axioms integralMatrix_inv_mulVec_bound
#print axioms exists_zero_for_integral_series_preserving_jacobian

end LiftingCharZero.PadicFixedDeterminant

/-! ## Formal differentiation and evaluation -/
open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 160000

variable {σ R S : Type*} [CommRing R] [CommRing S]

/-- Coefficientwise differentiation commutes with changing coefficients. -/
theorem formalPartialDerivative_map (φ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    formalPartialDerivative i (MvPowerSeries.map φ f) =
      MvPowerSeries.map φ (formalPartialDerivative i f) := by
  ext d
  simp only [coeff_formalPartialDerivative, coeff_map, map_mul, map_natCast]

section Eval

variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
variable [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
variable [CompleteSpace S] [T2Space S] [IsLinearTopology S S]

/-- Evaluation after mapping coefficients is the same convergent series
as evaluation with the original coefficient homomorphism. -/
theorem eval₂_map_of_continuous (φ : R →+* S) (cφ : Continuous φ)
    (a : σ → S) (ha : HasEval a) (f : MvPowerSeries σ R) :
    eval₂ (RingHom.id S) a (MvPowerSeries.map φ f) = eval₂ φ a f := by
  have h := hasSum_eval₂ (φ := RingHom.id S) continuous_id ha (MvPowerSeries.map φ f)
  simp only [RingHom.id_apply, coeff_map] at h
  exact h.unique (hasSum_eval₂ cφ ha f)

end Eval

variable [Fintype σ] [DecidableEq σ]

/-- The determinant of the selected formal partials over the original
coefficient ring before evaluating along an arc or at a lifted point. -/
def formalJacobianDet (f : σ → MvPowerSeries σ R) : MvPowerSeries σ R :=
  (Matrix.of fun j i => formalPartialDerivative i (f j)).det

section Comparison

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]

/-- The Jacobian determinant controlled by Hensel is the evaluation of the
same formal minor used in the special-fibre arc argument. -/
theorem eval_formalJacobianDet_eq_integralJacobian
    (φ : R →+* ultrametricIntegralRing K) (cφ : Continuous φ)
    (f : σ → MvPowerSeries σ R)
    (a : σ → ultrametricIntegralRing K) (ha : HasEval a) :
    eval₂ φ a (formalJacobianDet f) =
      (integralEquationsJacobian (K := K) (fun j => MvPowerSeries.map φ (f j)) a ha).det := by
  let E := eval₂Hom cφ ha
  rw [← coe_eval₂Hom cφ ha]
  unfold formalJacobianDet
  rw [E.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  change E (formalPartialDerivative i (f j)) =
    translatedLinearCoeff (S := ultrametricIntegralRing K) (MvPowerSeries.map φ (f j)) a ha i
  rw [translatedLinearCoeff_eq_eval_formalPartialDerivative, formalPartialDerivative_map,
    eval₂_map_of_continuous φ cφ a ha, show ⇑E = eval₂ φ a from coe_eval₂Hom cφ ha]

end Comparison

#print axioms eval₂_map_of_continuous
#print axioms eval_formalJacobianDet_eq_integralJacobian

end LiftingCharZero.PadicFixedDeterminant

/-! ## Square systems with a depth bound -/
open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "O" => ultrametricIntegralRing K

omit [CompleteSpace K] in
private theorem norm_mul_pow_integral (π z : O) (m : ℕ) : ‖π ^ m * z‖ = ‖π‖ ^ m * ‖z‖ := by
  change ‖(π : K) ^ m * (z : K)‖ = ‖(π : K)‖ ^ m * ‖(z : K)‖
  rw [norm_mul, norm_pow]

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]

/-- The depth comparison supplied by a mixed-characteristic formal arc
implies correction of the same formal equations, with a nonzero evaluation
of the original selected formal Jacobian minor at the corrected point. -/
theorem exists_zero_of_formal_equations_of_depth
    (φ : R →+* O) (cφ : Continuous φ) (f : σ → MvPowerSeries σ R)
    (a : σ → O) (ha : HasEval a) (haSmall : ∀ i, ‖a i‖ < 1)
    (π : O) (hπpos : 0 < ‖π‖) (hπsmall : ‖π‖ < 1)
    (e m : ℕ) (he : 2 * m < e)
    (happrox : ∀ j, eval₂ φ a (f j) ∈ Ideal.span ({π ^ e} : Set O))
    (u : O) (hu : IsUnit u) (hJ : eval₂ φ a (formalJacobianDet f) = π ^ m * u) :
    ∃ (x : σ → O) (_ : HasEval x),
      ‖integralPoint x - integralPoint a‖ ≤ ‖π‖ ^ (e-m) ∧
      (∀ j, eval₂ φ x (f j) = 0) ∧
      ‖eval₂ φ x (formalJacobianDet f)‖ = ‖π‖ ^ m ∧
      eval₂ φ x (formalJacobianDet f) ≠ (0 : O) := by
  let F j := MvPowerSeries.map φ (f j)
  let r : ℝ≥0 := ⟨‖π‖ ^ (e-m), pow_nonneg (norm_nonneg _) _⟩
  have hJnorm : ‖(integralEquationsJacobian (K := K) F a ha).det‖ = ‖π‖ ^ m := by
    rw [← eval_formalJacobianDet_eq_integralJacobian φ cφ f a ha, hJ, norm_mul_pow_integral,
      (isUnit_iff_norm_integral_eq_one u).mp hu, mul_one]
  have hrad : (r : ℝ) < ‖(integralEquationsJacobian (K := K) F a ha).det‖ := by
    rw [hJnorm]
    exact pow_lt_pow_right_of_lt_one₀ hπpos hπsmall (by omega)
  have hdepth : ‖evalIntegralEquations F (integralPoint a)‖ ≤
      (r : ℝ) * ‖(integralEquationsJacobian (K := K) F a ha).det‖ := by
    rw [hJnorm]
    change ‖evalIntegralEquations F (integralPoint a)‖ ≤ ‖π‖ ^ (e-m) * ‖π‖ ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e)]
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) e)).mpr
    intro j
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (happrox j)
    rw [evalIntegralEquations_at_integralPoint F a j]
    change ‖eval₂ (RingHom.id O) a (MvPowerSeries.map φ (f j))‖ ≤ ‖π‖ ^ e
    rw [eval₂_map_of_continuous φ cφ a ha, hz, norm_mul_pow_integral]
    exact (mul_le_mul_of_nonneg_left (norm_integral_element K z) (pow_nonneg (norm_nonneg _) e)).trans_eq (mul_one _)
  obtain ⟨x, hx, hball, hzero, hnorm, hne⟩ :=
    exists_zero_for_integral_series_preserving_jacobian F a ha haSmall r hrad hdepth
  refine ⟨x, hx, ?_, ?_, ?_, ?_⟩
  · have hb : dist (integralPoint x) (integralPoint a) ≤ ‖π‖ ^ (e - m) :=
      Metric.mem_closedBall.mp hball
    simpa only [dist_eq_norm] using hb
  · intro j
    rw [← eval₂_map_of_continuous φ cφ x hx]
    exact hzero j
  · rw [eval_formalJacobianDet_eq_integralJacobian φ cφ f x hx, hnorm, hJnorm]
  · rw [eval_formalJacobianDet_eq_integralJacobian φ cφ f x hx]
    exact hne

#print axioms exists_zero_of_formal_equations_of_depth

end LiftingCharZero.PadicFixedDeterminant

/-! ## Correction in selected coordinates -/
open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal Matrix

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

variable {σ τ K : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "O" => ultrametricIntegralRing K

/-- Vary the active coordinates over the ambient field and keep the other
coordinates fixed at their integral values. -/
def selectedIntegralEval (F : σ → MvPowerSeries (σ ⊕ τ) O) (c : τ → O)
    (x : σ → K) : σ → K := by
  classical
  exact if h : ∀ i, ‖x i‖ ≤ 1 then
    fun j => (eval₂ (RingHom.id O) (Sum.elim (fun i => ⟨x i, h i⟩) c) (F j) : O)
  else 0

omit [Fintype τ] [DecidableEq σ] [CompleteSpace K] in
theorem selectedIntegralEval_at_integralPoint (F : σ → MvPowerSeries (σ ⊕ τ) O)
    (c : τ → O) (a : σ → O) (j : σ) :
    selectedIntegralEval F c (integralPoint a) j = (eval₂ (RingHom.id O) (Sum.elim a c) (F j) : O) := by
  classical
  have h : ∀ i, ‖integralPoint a i‖ ≤ 1 := fun i => norm_integral_element K (a i)
  unfold selectedIntegralEval
  rw [dif_pos h]
  rfl

/-- Only the Jacobian columns corresponding to active coordinates enter
the square Newton correction. -/
def selectedIntegralJacobian (F : σ → MvPowerSeries (σ ⊕ τ) O)
    (a : (σ ⊕ τ) → O) (ha : HasEval a) : Matrix σ σ O :=
  fun j i => translatedLinearCoeff (F j) a ha (.inl i)

private def selectedDerivative (F : σ → MvPowerSeries (σ ⊕ τ) O)
    (a : (σ ⊕ τ) → O) (ha : HasEval a) : (σ → K) →+ σ → K :=
  ((selectedIntegralJacobian F a ha).map (ultrametricIntegralRing K).subtype).mulVecLin.toAddMonoidHom

omit [DecidableEq σ] in
/-- The usual Taylor estimate survives fixing the inactive coordinates and
uses exactly the selected square Jacobian matrix. -/
theorem selectedIntegralEval_taylor
    (F : σ → MvPowerSeries (σ ⊕ τ) O) (a : σ → O) (c : τ → O)
    (ha : HasEval (Sum.elim a c))
    (r : ℝ≥0) (hr : (r : ℝ) < 1)
    (x : σ → K) (hx : x ∈ closedBall (integralPoint a) (r : ℝ))
    (y : σ → K) (hy : y ∈ closedBall (integralPoint a) (r : ℝ)) :
    ‖selectedIntegralEval F c x - selectedIntegralEval F c y -
      selectedDerivative F (Sum.elim a c) ha (x-y)‖ ≤ (r : ℝ) * ‖x-y‖ := by
  classical
  have hx' : ‖x - integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hx
  have hy' : ‖y - integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hy
  have hxi := mem_integral_of_mem_closedBall hr.le hx
  have hyi := mem_integral_of_mem_closedBall hr.le hy
  let X' : (σ ⊕ τ) → O := Sum.elim (fun i => ⟨x i, hxi i⟩) c
  let Y' : (σ ⊕ τ) → O := Sum.elim (fun i => ⟨y i, hyi i⟩) c
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg r.coe_nonneg (norm_nonneg _))).mpr
  intro j
  have h := eval_integral_taylor_on_polydisc (norm_integral_element K) (F j) (Sum.elim a c) X' Y' ha
    (r : ℝ) ‖x-y‖ r.coe_nonneg hr (norm_nonneg _)
    (fun i => by cases i with
      | inl i => exact (norm_le_pi_norm (x - integralPoint a) i).trans hx'
      | inr i => simp [X', r.coe_nonneg])
    (fun i => by cases i with
      | inl i => exact (norm_le_pi_norm (y - integralPoint a) i).trans hy'
      | inr i => simp [Y', r.coe_nonneg])
    (fun i => by cases i with
      | inl i => exact norm_le_pi_norm (x-y) i
      | inr i => simp [X', Y'])
  have hcast := h
  change ‖((eval₂ _ X' (F j) - eval₂ _ Y' (F j) -
    ∑ i, translatedLinearCoeff (F j) (Sum.elim a c) ha i * (X' i - Y' i) : O) : K)‖ ≤ _ at hcast
  push_cast at hcast
  rw [Fintype.sum_sum_type] at hcast
  simp only [X', Y', Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at hcast
  change ‖(selectedIntegralEval F c x j - selectedIntegralEval F c y j) -
    ∑ i, (translatedLinearCoeff (S := O) (F j) (Sum.elim a c) ha (.inl i) : K) * (x i-y i)‖ ≤ _
  rw [selectedIntegralEval, dif_pos hxi, selectedIntegralEval, dif_pos hyi]
  exact hcast

omit [DecidableEq σ] [CompleteSpace K] in
private theorem hasEval_selected_coordinates (a : σ → O) (c : τ → O)
    (ha : ∀ i, ‖a i‖ < 1) (hc : ∀ j, ‖c j‖ < 1) : HasEval (Sum.elim a c) :=
  hasEval_of_norm_lt_one (Sum.elim a c) (fun i => by cases i with
    | inl i => exact ha i
    | inr i => exact hc i)

/-- Correct only the active coordinates of the approximate solution. The
inactive coordinates remain fixed and the selected determinant stays nonzero. -/
theorem exists_zero_for_integral_series_in_selected_coordinates
    (F : σ → MvPowerSeries (σ ⊕ τ) O) (a : σ → O) (c : τ → O)
    (ha : HasEval (Sum.elim a c)) (haSmall : ∀ i, ‖a i‖ < 1) (hcSmall : ∀ j, ‖c j‖ < 1)
    (r : ℝ≥0) (hrad : (r : ℝ) < ‖(selectedIntegralJacobian F (Sum.elim a c) ha).det‖)
    (hdepth : ‖selectedIntegralEval F c (integralPoint a)‖ ≤
      (r : ℝ) * ‖(selectedIntegralJacobian F (Sum.elim a c) ha).det‖) :
    ∃ (x : σ → O) (hx : HasEval (Sum.elim x c)),
      integralPoint x ∈ closedBall (integralPoint a) (r : ℝ) ∧
      (∀ j, eval₂ (RingHom.id O) (Sum.elim x c) (F j) = 0) ∧
      ‖(selectedIntegralJacobian F (Sum.elim x c) hx).det‖ =
        ‖(selectedIntegralJacobian F (Sum.elim a c) ha).det‖ ∧
      (selectedIntegralJacobian F (Sum.elim x c) hx).det ≠ (0 : O) := by
  let A := selectedIntegralJacobian F (Sum.elim a c) ha
  let ι := (ultrametricIntegralRing K).subtype
  let B := ι.mapMatrix A
  have hrad' : (r : ℝ) < 1 := hrad.trans_le (norm_integral_element K A.det)
  have hpos : 0 < ‖A.det‖ := r.coe_nonneg.trans_lt hrad
  have hB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    change (ι.mapMatrix A).det ≠ 0
    rw [← ι.map_det]
    intro h
    exact (norm_pos_iff.mp hpos) (Subtype.ext h)
  let b : ℝ≥0 := ⟨‖A.det‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
  let Jinv := (Matrix.mulVecLin B⁻¹).toAddMonoidHom
  let J := selectedDerivative F (Sum.elim a c) ha
  have hleft : Function.LeftInverse Jinv J := by
    intro z
    change B⁻¹ *ᵥ (B *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  have hright : Function.LeftInverse J Jinv := by
    intro z
    change B *ᵥ (B⁻¹ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
  have hbase : (b : ℝ) * ‖selectedIntegralEval F c (integralPoint a)‖ ≤ r := by
    change ‖A.det‖⁻¹ * ‖selectedIntegralEval F c (integralPoint a)‖ ≤ r
    calc
      _ ≤ ‖A.det‖⁻¹ * ((r : ℝ) * ‖A.det‖) := mul_le_mul_of_nonneg_left hdepth (inv_nonneg.mpr hpos.le)
      _ = r := by rw [← mul_left_comm (r : ℝ), inv_mul_cancel₀ hpos.ne', mul_one]
  have hcontract : b * r < 1 := by
    apply NNReal.coe_lt_coe.mp
    change ‖A.det‖⁻¹ * (r : ℝ) < 1
    rw [← div_eq_inv_mul]
    exact (div_lt_one hpos).mpr hrad
  let := isUltrametricPi (σ := σ) (K := K)
  obtain ⟨x, ⟨hx, hfx⟩, _⟩ := exists_unique_zero_in_ultrametric_hensel_ball
    (selectedIntegralEval F c) (integralPoint a) r b J Jinv hleft hright.injective
    (integralMatrix_inv_mulVec_bound A) hbase hcontract (selectedIntegralEval_taylor F a c ha r hrad')
  have hxi := mem_integral_of_mem_closedBall hrad'.le hx
  let y : σ → O := fun i => ⟨x i, hxi i⟩
  have hyx : integralPoint y = x := rfl
  have hxy : ∀ i, ‖y i - a i‖ ≤ (r : ℝ) := by
    have hdist : ‖x-integralPoint a‖ ≤ (r : ℝ) := by simpa [dist_eq_norm] using hx
    exact fun i => (norm_le_pi_norm (x-integralPoint a) i).trans hdist
  have hySmall (i : σ) : ‖y i‖ < 1 := by
    calc
      ‖y i‖ = ‖(y i - a i) + a i‖ := by rw [sub_add_cancel]
      _ ≤ max ‖y i-a i‖ ‖a i‖ := IsUltrametricDist.isNonarchimedean_norm _ _
      _ < 1 := max_lt ((hxy i).trans_lt hrad') (haSmall i)
  let hyEval := hasEval_selected_coordinates y c hySmall hcSmall
  let D := (selectedIntegralJacobian F (Sum.elim y c) hyEval).det
  have hv : ‖D - A.det‖ ≤ (r : ℝ) := by
    let : NormMulClass O := ⟨fun u v => norm_mul (u : K) (v : K)⟩
    apply integralMatrix_det_sub_bound (norm_integral_element K) _ _ _ r.coe_nonneg
    intro j i
    apply translatedLinearCoeff_sub_bound (norm_integral_element K) (F j) (Sum.elim a c)
      (Sum.elim y c) ha hyEval (.inl i) (r : ℝ) r.coe_nonneg hrad'
    · intro i'
      cases i' with
      | inl p => exact hxy p
      | inr q => simp [r.coe_nonneg]
    · intro hpos'
      obtain ⟨t, htpos, ht⟩ := NormedField.exists_norm_lt K hpos'
      exact ⟨⟨t, ht.le.trans hrad'.le⟩, htpos, ht.le⟩
  have hdist : dist D A.det < dist A.det 0 := by
    rw [dist_eq_norm, dist_zero_right]
    exact hv.trans_lt hrad
  have hD := IsUltrametricDist.dist_eq_max_of_dist_ne_dist D A.det 0 hdist.ne
  rw [max_eq_right hdist.le, dist_zero_right, dist_zero_right] at hD
  refine ⟨y, hyEval, hyx ▸ hx, ?_, hD, norm_pos_iff.mp (hD.symm ▸ hpos)⟩
  intro j
  apply Subtype.ext
  change ((eval₂ (RingHom.id O) (Sum.elim y c) (F j) : O) : K) = 0
  rw [← selectedIntegralEval_at_integralPoint F c y j, hyx, hfx]
  rfl

#print axioms selectedIntegralEval_taylor
#print axioms exists_zero_for_integral_series_in_selected_coordinates

end LiftingCharZero.PadicFixedDeterminant

/-! ## Formal depth in selected coordinates -/
open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries Metric NNReal

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000

variable {σ τ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- The formal minor over the original coefficient ring along the chosen
active columns. -/
def formalSelectedJacobianDet (f : σ → MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries (σ ⊕ τ) R :=
  (Matrix.of fun j i => formalPartialDerivative (Sum.inl i : σ ⊕ τ) (f j)).det

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
local notation "O" => ultrametricIntegralRing K

/-- The minor used by correction is the value of the same original formal
minor after a continuous change of coefficients. -/
theorem eval_formalSelectedJacobianDet
    (φ : R →+* O) (cφ : Continuous φ)
    (f : σ → MvPowerSeries (σ ⊕ τ) R) (a : (σ ⊕ τ) → O) (ha : HasEval a) :
    eval₂ φ a (formalSelectedJacobianDet f) =
      (selectedIntegralJacobian (K := K) (fun j => MvPowerSeries.map φ (f j)) a ha).det := by
  let E := eval₂Hom cφ ha
  rw [← coe_eval₂Hom cφ ha]
  unfold formalSelectedJacobianDet
  rw [E.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  change E (formalPartialDerivative (.inl i) (f j)) =
    translatedLinearCoeff (S := O) (MvPowerSeries.map φ (f j)) a ha (.inl i)
  rw [translatedLinearCoeff_eq_eval_formalPartialDerivative, formalPartialDerivative_map,
    eval₂_map_of_continuous φ cφ a ha, show ⇑E = eval₂ φ a from coe_eval₂Hom cφ ha]

/-- Correct the active coordinates using the numerical depth from the
mixed-characteristic formal arc. The original equations vanish and the same
formal selected Jacobian retains nonzero value. -/
theorem exists_zero_of_formal_selected_equations_of_depth [Fintype τ]
    (φ : R →+* O) (cφ : Continuous φ) (f : σ → MvPowerSeries (σ ⊕ τ) R)
    (a : σ → O) (c : τ → O) (ha : HasEval (Sum.elim a c))
    (haSmall : ∀ i, ‖a i‖ < 1) (hcSmall : ∀ i, ‖c i‖ < 1)
    (π : O) (hπpos : 0 < ‖π‖) (hπsmall : ‖π‖ < 1)
    (e m : ℕ) (he : 2 * m < e)
    (happrox : ∀ j, eval₂ φ (Sum.elim a c) (f j) ∈ Ideal.span ({π ^ e} : Set O))
    (u : O) (hu : IsUnit u) (hJ : eval₂ φ (Sum.elim a c) (formalSelectedJacobianDet f) = π ^ m * u) :
    ∃ (x : σ → O) (_ : HasEval (Sum.elim x c)),
      ‖integralPoint x - integralPoint a‖ ≤ ‖π‖ ^ (e-m) ∧
      (∀ j, eval₂ φ (Sum.elim x c) (f j) = 0) ∧
      ‖eval₂ φ (Sum.elim x c) (formalSelectedJacobianDet f)‖ = ‖π‖ ^ m ∧
      eval₂ φ (Sum.elim x c) (formalSelectedJacobianDet f) ≠ (0 : O) := by
  let F j := MvPowerSeries.map φ (f j)
  let r : ℝ≥0 := ⟨‖π‖ ^ (e-m), pow_nonneg (norm_nonneg _) _⟩
  have hpow (z : O) (n : ℕ) : ‖π ^ n * z‖ = ‖π‖ ^ n * ‖z‖ := by
    change ‖(π : K) ^ n * (z : K)‖ = ‖(π : K)‖ ^ n * ‖(z : K)‖
    rw [norm_mul, norm_pow]
  have hJnorm : ‖(selectedIntegralJacobian (K := K) F (Sum.elim a c) ha).det‖ = ‖π‖ ^ m := by
    rw [← eval_formalSelectedJacobianDet φ cφ f (Sum.elim a c) ha, hJ, hpow,
      (isUnit_iff_norm_integral_eq_one u).mp hu, mul_one]
  have hrad : (r : ℝ) < ‖(selectedIntegralJacobian (K := K) F (Sum.elim a c) ha).det‖ := by
    rw [hJnorm]
    exact pow_lt_pow_right_of_lt_one₀ hπpos hπsmall (by omega)
  have hdepth : ‖selectedIntegralEval F c (integralPoint a)‖ ≤
      (r : ℝ) * ‖(selectedIntegralJacobian (K := K) F (Sum.elim a c) ha).det‖ := by
    rw [hJnorm]
    change ‖selectedIntegralEval F c (integralPoint a)‖ ≤ ‖π‖ ^ (e-m) * ‖π‖ ^ m
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ e)]
    apply (pi_norm_le_iff_of_nonneg (pow_nonneg (norm_nonneg _) e)).mpr
    intro j
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (happrox j)
    rw [selectedIntegralEval_at_integralPoint F c a j]
    change ‖eval₂ (RingHom.id O) (Sum.elim a c) (MvPowerSeries.map φ (f j))‖ ≤ ‖π‖ ^ e
    rw [eval₂_map_of_continuous φ cφ (Sum.elim a c) ha, hz, hpow]
    exact (mul_le_mul_of_nonneg_left (norm_integral_element K z) (pow_nonneg (norm_nonneg _) e)).trans_eq (mul_one _)
  obtain ⟨x, hx, hball, hzero, hnorm, hne⟩ :=
    exists_zero_for_integral_series_in_selected_coordinates F a c ha haSmall hcSmall r hrad hdepth
  refine ⟨x, hx, ?_, ?_, ?_, ?_⟩
  · have hb : dist (integralPoint x) (integralPoint a) ≤ ‖π‖ ^ (e - m) :=
      Metric.mem_closedBall.mp hball
    simpa only [dist_eq_norm] using hb
  · intro j
    rw [← eval₂_map_of_continuous φ cφ (Sum.elim x c) hx]
    exact hzero j
  · rw [eval_formalSelectedJacobianDet φ cφ f (Sum.elim x c) hx, hnorm, hJnorm]
  · rw [eval_formalSelectedJacobianDet φ cφ f (Sum.elim x c) hx]
    exact hne

#print axioms eval_formalSelectedJacobianDet
#print axioms exists_zero_of_formal_selected_equations_of_depth

end LiftingCharZero.PadicFixedDeterminant

/-! ## Analytic chart at the corrected point -/
open scoped MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

variable {σ τ K : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "O" => ultrametricIntegralRing433 K

/-- From the strict depth inequality in the integral formal equations, correct
the selected coordinates to a genuine solution and put the same equations
in analytic coordinates at the corrected point. Both parts use the actual
formal partial derivatives over the same valuation subring. -/
theorem exact_formal_point_and_analytic_chart_of_depth433
    (f : σ → MvPowerSeries (σ ⊕ τ) O) (a : σ → O) (c : τ → O)
    (ha : ∀ i, ‖a i‖ < 1) (hc : ∀ j, ‖c j‖ < 1)
    (π : O) (hπpos : 0 < ‖π‖) (hπsmall : ‖π‖ < 1)
    (e m : ℕ) (he : 2 * m < e)
    (happrox : ∀ j, eval₂ (RingHom.id O) (Sum.elim a c) (f j) ∈ Ideal.span ({π ^ e} : Set O))
    (u : O) (hu : IsUnit u)
    (hminor : eval₂ (RingHom.id O) (Sum.elim a c) (formalSelectedJacobianDet f) = π ^ m * u) :
    ∃ x : σ → O,
      ‖integralPoint x - integralPoint a‖ ≤ ‖π‖ ^ (e - m) ∧
      (∀ j, eval₂ (RingHom.id O) (Sum.elim x c) (f j) = 0) ∧
      ‖eval₂ (RingHom.id O) (Sum.elim x c) (formalSelectedJacobianDet f)‖ = ‖π‖ ^ m ∧
      let aK : (σ ⊕ τ) → K := fun j => ((Sum.elim x c j : O) : K)
      let F (z : (σ ⊕ τ) → K) (j : σ) :=
        fieldFormalEvaluation (MvPowerSeries.map (ultrametricIntegralRing433 K).subtype (f j)) z
      let free (z : (σ ⊕ τ) → K) (j : τ) := z (Sum.inr j)
      ∃ chart : (τ → K) → ((σ ⊕ τ) → K),
        AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
        (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
        (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z) ∧
        Fintype.card (σ ⊕ τ) - Fintype.card σ = Fintype.card τ := by
  have haEval : HasEval (Sum.elim a c) := hasEval_of_norm_lt_one _ fun j => by
    cases j with
    | inl i => exact ha i
    | inr i => exact hc i
  obtain ⟨x, _, hx, hzeros, hnorm, hminor'⟩ :=
    exists_zero_of_formal_selected_equations_of_depth (RingHom.id O) continuous_id f a c
      haEval ha hc π hπpos hπsmall e m he happrox u hu hminor
  have hrad : ‖π‖ ^ (e - m) < 1 := pow_lt_one₀ hπpos.le hπsmall (by omega)
  have hxSmall (i : σ) : ‖x i‖ < 1 := by
    have hi : ‖x i - a i‖ ≤ ‖π‖ ^ (e - m) :=
      (norm_le_pi_norm (integralPoint x - integralPoint a) i).trans hx
    calc
      ‖x i‖ = ‖(x i - a i) + a i‖ := by rw [sub_add_cancel]
      _ ≤ max ‖x i - a i‖ ‖a i‖ := IsUltrametricDist.isNonarchimedean_norm _ _
      _ < 1 := max_lt (hi.trans_lt hrad) (ha i)
  have hsmall : ∀ i, ‖Sum.elim x c i‖ < 1 := fun i => by
    cases i with
    | inl j => exact hxSmall j
    | inr j => exact hc j
  exact ⟨x, hx, hzeros, hnorm,
    exists_analytic_chart_at_valuation_ring_formal_zero f (Sum.elim x c) hsmall hzeros hminor'⟩

#print axioms exact_formal_point_and_analytic_chart_of_depth433

end LiftingCharZero.PadicFixedDeterminant
