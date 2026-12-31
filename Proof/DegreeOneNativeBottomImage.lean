module

public import DegreeOneCocycleModel

@[expose] public section


/-! Pointwise boundary comparisons give equality with the image under
the actual coefficient map in continuous degree-one cohomology. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh CategoryTheory

attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 350000

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B : Rep.{0} k G} [IsDiscreteRep A] [IsDiscreteRep B]

theorem degreeOne_nativeCocycleValues_crossed (z : cocycles A 1) (g h : G) :
    degreeOneCocycleValue A z (g * h) =
      degreeOneCocycleValue A z g + A.ρ g (degreeOneCocycleValue A z h) := by
  have e := congrFun (d_cocycleι z) ![g, h]
  rw [inhomogeneousCochains_d_one_apply_vec, Pi.zero_apply] at e
  change A.ρ g (degreeOneCocycleValue A z h) - degreeOneCocycleValue A z (g * h) +
    degreeOneCocycleValue A z g = 0 at e
  exact (sub_eq_zero.mp (by convert e using 1; abel)).symm

theorem degreeOne_class_eq_map_of_boundary_values (i : B ⟶ A)
    (a : cocycles A 1) (b : cocycles B 1) (w : A)
    (values : ∀ g, degreeOneCocycleValue A a g =
      i.hom (degreeOneCocycleValue B b g) + (A.ρ g w - w)) :
    cohomologyπ A 1 a = (cohomologyMap i 1).hom (cohomologyπ B 1 b) := by
  rw [cohomologyMap_cohomologyπ, ← sub_eq_zero, ← map_sub, degreeOneCocycle_zero_iff_boundary]
  refine ⟨w, ?_⟩
  intro g
  change cochainOf A (cocycleι A 1 (a - HomologicalComplex.cyclesMap (cochainsMap i) 1 b)) ![g] =
    A.ρ g w - w
  rw [map_sub, OrderTwo.cochainOf_sub, Pi.sub_apply, cochainOf_cocycleι_cyclesMap]
  change degreeOneCocycleValue A a g - i.hom (degreeOneCocycleValue B b g) = A.ρ g w - w
  rw [values]
  abel

#print axioms degreeOne_nativeCocycleValues_crossed
#print axioms degreeOne_class_eq_map_of_boundary_values

end LiftingAudit
