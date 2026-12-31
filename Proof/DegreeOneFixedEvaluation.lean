module

public import DegreeOneCrossedQuotient

@[expose] public section


/-! Evaluation of a native degree-one class on an element that acts
trivially, and its compatibility with group restriction. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh CategoryTheory

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1000000

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]

theorem degreeOneCocycleValue_eq_of_class_eq (g : G) (hg : A.ρ g = 1)
    (z w : cocycles A 1) (h : cohomologyπ A 1 z = cohomologyπ A 1 w) :
    degreeOneCocycleValue A z g = degreeOneCocycleValue A w g := by
  have hz : cohomologyπ A 1 (z - w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (degreeOneCocycle_zero_iff_boundary A (z - w)).mp hz
  have ha := hm g
  rw [hg, Module.End.one_apply, sub_self] at ha
  apply sub_eq_zero.mp
  simpa only [degreeOneCocycleValue, map_sub, OrderTwo.cochainOf_sub, Pi.sub_apply] using ha

def degreeOneFixedEvaluation (g : G) (x : cohomology A 1) : A :=
  degreeOneCocycleValue A (Classical.choose (cohomologyπ_surjective A 1 x)) g

theorem degreeOneFixedEvaluation_class (g : G) (hg : A.ρ g = 1) (z : cocycles A 1) :
    degreeOneFixedEvaluation A g (cohomologyπ A 1 z) = degreeOneCocycleValue A z g :=
  degreeOneCocycleValue_eq_of_class_eq A g hg _ z
    (Classical.choose_spec (cohomologyπ_surjective A 1 _))

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ψ : H →ₜ* G)

def degreeOneRestriction (x : cohomology A 1) : cohomology (Rep.res ψ.toMonoidHom A) 1 :=
  let _ := isDiscreteRep_res_toMonoidHom ψ A
  cohomologyMapAlong ψ.toMonoidHom ψ.continuous (𝟙 _) 1 x

theorem degreeOneFixedEvaluation_restrict (h : H) (hf : A.ρ (ψ h) = 1) (x : cohomology A 1) :
    let D := Rep.res ψ.toMonoidHom A
    let _ : IsDiscreteRep D := isDiscreteRep_res_toMonoidHom ψ A
    degreeOneFixedEvaluation D h (degreeOneRestriction A ψ x) = degreeOneFixedEvaluation A (ψ h) x := by
  dsimp only
  let D := Rep.res ψ.toMonoidHom A
  let : IsDiscreteRep D := isDiscreteRep_res_toMonoidHom ψ A
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 1 x
  have hd : D.ρ h = 1 := hf
  rw [degreeOneRestriction, cohomologyMapAlong_cohomologyπ,
    degreeOneFixedEvaluation_class D h hd, degreeOneFixedEvaluation_class A (ψ h) hf]
  exact degreeOneCocycleValue_restrict A ψ z h

#print axioms degreeOneFixedEvaluation_class
#print axioms degreeOneFixedEvaluation_restrict

end LiftingAudit
