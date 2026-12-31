module

public import GroundTheory.ProfiniteCohomology.GaloisCohomology.UnitsInflationCochainsFHomApply

@[expose] public section


/-! Realize a given additive action as a coefficient representation for
the original continuous-cohomology API. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

set_option Elab.async false
set_option maxHeartbeats 850000

variable {G A : Type} [Group G] [AddCommGroup A]

def nativeAdditiveActionRepresentation433 (act : G →* AddMonoid.End A) :
    Representation (ULift.{0} ℤ) G A where
  toFun := fun g => uliftIntLinearMap.{0} (act g)
  map_one' := by
    apply LinearMap.ext
    intro x
    change act 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change act (g * h) x = act g (act h x)
    rw [map_mul]
    rfl

abbrev nativeAdditiveActionRep433 (act : G →* AddMonoid.End A) : Rep.{0} (ULift.{0} ℤ) G :=
  Rep.of (nativeAdditiveActionRepresentation433 act)

theorem nativeAdditiveActionRep_action433 (act : G →* AddMonoid.End A) (g : G) (x : A) :
    (nativeAdditiveActionRep433 act).ρ g x = act g x := rfl

variable [TopologicalSpace G]

theorem nativeAdditiveActionRep_isDiscrete433 (act : G →* AddMonoid.End A)
    (hAct : ∀ x : A, IsLocallyConstant (fun g : G => act g x)) :
    IsDiscreteRep (nativeAdditiveActionRep433 act) := by
  constructor
  intro x
  change IsOpen ((fun g : G => act g x) ⁻¹' {x})
  exact hAct x {x}

#print axioms nativeAdditiveActionRep_action433
#print axioms nativeAdditiveActionRep_isDiscrete433

end LiftingAudit
