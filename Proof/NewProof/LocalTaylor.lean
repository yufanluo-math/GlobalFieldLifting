module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local lower bounds for injective differentials and a Taylor
estimate uniform on compact sets, over any complete nontrivially normed
field. The proof uses strict differentiability, not a real mean-value
theorem. -/
noncomputable section
namespace NewProof.Local
open Filter Topology Metric

variable {E X Y V : Type} [NontriviallyNormedField E]
  [NormedAddCommGroup X] [NormedSpace E X]
  [NormedAddCommGroup Y] [NormedSpace E Y]
  [NormedAddCommGroup V] [NormedSpace E V]

omit [NormedSpace E X] in
theorem local_lower_bound [CompleteSpace E] [FiniteDimensional E Y]
    {D : X → V →L[E] Y} {x : X} (hc : ContinuousAt D x)
    (hi : Function.Injective (D x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ v, ‖v‖ ≤ C * ‖D y v‖ := by
  obtain ⟨L,hL⟩ := (D x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let T : Y →L[E] V := L.toContinuousLinearMap
  let B := ‖T‖ + 1
  have hB : 0 < B := by unfold B; positivity
  have lower (v : V) : ‖v‖ ≤ B * ‖D x v‖ := by
    have hv : T (D x v) = v := DFunLike.congr_fun hL v
    exact (congrArg norm hv).symm.le.trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have hev : ∀ᶠ y in 𝓝 x, B * ‖D x - D y‖ < 1 / 2 :=
    (continuousAt_const.mul (continuousAt_const.sub hc).norm).eventually_lt continuousAt_const
      (by simp)
  refine ⟨2*B, by positivity, ?_⟩
  filter_upwards [hev] with y hy
  intro v
  have he := (D x - D y).le_opNorm v
  change ‖D x v - D y v‖ ≤ _ at he
  have hu : B * ‖D x v‖ ≤ 1/2 * ‖v‖ + B * ‖D y v‖ := by
    apply (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (D x v) (D y v)) hB.le).trans
    rw [mul_add]
    apply add_le_add_left
    exact (mul_le_mul_of_nonneg_left he hB.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))
  linarith [lower v]

variable [CompleteSpace Y] {f : X → Y}

theorem local_taylor {x : X} (ha : AnalyticAt E f x) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Set X, IsOpen s ∧ x ∈ s ∧ ∀ y ∈ s, ∀ z ∈ s,
      ‖f z - f y - fderiv E f y (z-y)‖ ≤ ε * ‖z-y‖ := by
  have he' : 0 < ε / 2 := half_pos he
  obtain ⟨s,hs,hlin⟩ := ha.hasStrictFDerivAt.approximates_deriv_on_nhds
    (c := ⟨ε/2,he'.le⟩) (Or.inr he')
  have hd : ∀ᶠ y in 𝓝 x, ‖fderiv E f x - fderiv E f y‖ < ε / 2 :=
    (continuousAt_const.sub ha.fderiv.continuousAt).norm.eventually_lt continuousAt_const
      (by simpa using he')
  obtain ⟨t,ht,hopen,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hs hd)
  refine ⟨t,hopen,hx,?_⟩
  intro y hy z hz
  have h₁ : ‖f z - f y - fderiv E f x (z-y)‖ ≤ ε/2 * ‖z-y‖ :=
    hlin z (ht hz).1 y (ht hy).1
  have h₂ : ‖(fderiv E f x - fderiv E f y) (z-y)‖ ≤ ε/2 * ‖z-y‖ :=
    ((fderiv E f x - fderiv E f y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_of_lt (ht hy).2) (norm_nonneg _))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_apply, sub_add_sub_cancel, ← add_mul, add_halves] at h₃
  exact h₃

theorem uniform_taylor {s : Set X} (hs : IsCompact s)
    (ha : ∀ x ∈ s, AnalyticAt E f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, ‖y-x‖ < δ →
      ‖f y - f x - fderiv E f x (y-x)‖ ≤ ε * ‖y-x‖ := by
  choose U ho hx hU using fun x : s => local_taylor (ha x x.property) he
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric hs ho
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩ := hcover x hx
  exact hU i x (hi (mem_ball_self hδ)) y (hi (mem_ball.mpr (by rwa [dist_eq_norm])))

end NewProof.Local
