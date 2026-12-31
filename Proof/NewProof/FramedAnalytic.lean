module

public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Translating a smooth chart to actual matrix entries

The coordinates on the formal variables become actual entries after
one affine translation. We keep both a local parametrization and its
inverse on the zero locus.
-/
noncomputable section
namespace NewProof.Framed
open Filter
open scoped Topology
variable {K c u : Type} [NontriviallyNormedField K]

def free (x : (c ⊕ u) → K) (j : u) := x (Sum.inr j)

theorem free_add (x z : (c ⊕ u) → K) : free (x + z) = free x + free z := rfl
theorem free_sub (x z : (c ⊕ u) → K) : free (x - z) = free x - free z := rfl

variable [Fintype c] [Fintype u]

def Params (F : ((c ⊕ u) → K) → (c → K)) (a : (c ⊕ u) → K)
    (χ : (u → K) → (c ⊕ u) → K) : Prop :=
  AnalyticAt K χ (free a) ∧ χ (free a) = a ∧
  (∀ᶠ y in 𝓝 (free a), F (χ y) = 0 ∧ free (χ y) = y) ∧
  ∀ᶠ z in 𝓝 a, F z = 0 → χ (free z) = z

theorem translated {F : ((c ⊕ u) → K) → (c → K)} {a : (c ⊕ u) → K}
    {χ : (u → K) → (c ⊕ u) → K} (h : Params F a χ) (d : (c ⊕ u) → K) :
    Params (fun z => F (z - d)) (a + d) (fun y => χ (y - free d) + d) := by
  obtain ⟨han,hzero,hfor,hback⟩ := h
  have ht : AnalyticAt K (fun y => y - free d) (free (a + d)) :=
    analyticAt_id.sub analyticAt_const
  have center : free (a + d) - free d = free a := add_sub_cancel_right _ _
  have hy : Tendsto (fun y => y - free d) (𝓝 (free (a+d))) (𝓝 (free a)) := by
    exact center ▸ ht.continuousAt.tendsto
  have hz : Tendsto (fun z => z - d) (𝓝 (a+d)) (𝓝 a) := by
    have ht' : ContinuousAt (fun z => z - d) (a + d) :=
      continuousAt_id.sub continuousAt_const
    simpa only [add_sub_cancel_right] using ht'.tendsto
  refine ⟨?_,by dsimp only; rw [center,hzero],?_,?_⟩
  · have hχ : AnalyticAt K χ (free (a + d) - free d) := center.symm ▸ han
    exact (hχ.comp (f := fun y => y - free d) ht).add analyticAt_const
  · filter_upwards [hy.eventually hfor] with y h
    exact ⟨by rw [add_sub_cancel_right]; exact h.1,by rw [free_add,h.2,sub_add_cancel]⟩
  · filter_upwards [hz.eventually hback] with z h
    intro he
    rw [← free_sub,h he,sub_add_cancel]

#print axioms translated
end NewProof.Framed
