module
public import Mathlib

public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Filter
open scoped Topology

variable {K E F P : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace K F]
variable [NormedAddCommGroup P] [NormedSpace K P]

/-- The projection to the free coordinates of a local analytic zero locus
has a two-sided analytic chart when the joint derivative is invertible. -/
theorem exists_analytic_free_coordinate_chart_of_derivative
    (f : E → F) (free : E → P) (a : E)
    (hf0 : f a = 0) (L : E ≃L[K] F × P)
    (han : AnalyticAt K (fun x => (f x, free x)) a)
    (hfd : HasFDerivAt (fun x => (f x, free x)) (L : E →L[K] F × P) a) :
    ∃ chart : P → E, AnalyticAt K chart (free a) ∧ chart (free a) = a ∧
      (∀ᶠ y in 𝓝 (free a), f (chart y) = 0 ∧ free (chart y) = y) ∧
      ∀ᶠ x in 𝓝 a, f x = 0 → chart (free x) = x := by
  let Φ : E → F × P := fun x => (f x, free x)
  obtain ⟨p, hp⟩ := han
  have hp' : HasFPowerSeriesAt Φ p a := hp
  have hlin : p 1 = (continuousMultilinearCurryFin1 K E (F × P)).symm L := by
    apply (continuousMultilinearCurryFin1 K E (F × P)).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hp'.hasFDerivAt.unique hfd
  have hd : HasStrictFDerivAt Φ (L : E →L[K] F × P) a := by
    have hs := hp'.hasStrictFDerivAt
    rw [hlin] at hs
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hs
  let U := hd.toOpenPartialHomeomorph Φ
  have ha : a ∈ U.source := hd.mem_toOpenPartialHomeomorph_source
  have ht : AnalyticAt K U.symm (Φ a) :=
    (U.hasFPowerSeriesAt_symm ha hp' hlin).analyticAt
  let j : P →L[K] F × P := ContinuousLinearMap.inr K F P
  have hj : j (free a) = Φ a := by
    change (0, free a) = (f a, free a)
    rw [hf0]
  let g : P → E := U.symm ∘ j
  have hg : AnalyticAt K g (free a) := by
    rw [← hj] at ht
    exact ht.comp (j.analyticAt (free a))
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · change U.symm (j (free a)) = a
    rw [hj]
    exact U.left_inv ha
  · have hright : ∀ᶠ z in 𝓝 (Φ a), Φ (U.symm z) = z := hd.eventually_right_inverse
    have hu : Tendsto j (𝓝 (free a)) (𝓝 (Φ a)) := hj ▸ j.continuous.continuousAt
    filter_upwards [hu.eventually hright] with y hy
    exact ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  · have hleft : ∀ᶠ x in 𝓝 a, U.symm (Φ x) = x := hd.eventually_left_inverse
    filter_upwards [hleft] with x hx hx0
    change U.symm (0, free x) = x
    rw [← hx0]
    exact hx

#print axioms exists_analytic_free_coordinate_chart_of_derivative

end LiftingCharZero.PadicFixedDeterminant
