module

public import GroundTheory.ProfiniteCohomology.LocalTateDuality.Bockstein
public import GroundTheory.ProfiniteCohomology.RealPlaces.OrderTwo

@[expose] public section


/-! The degree-one cohomology model uses the explicit continuous
crossed homomorphisms and coboundaries used in the seed. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]

/-- Values of a degree-one cocycle in the inhomogeneous cochain model. -/
abbrev degreeOneCocycleValue (z : cocycles A 1) (g : G) : A := cochainOf A (cocycleι A 1 z) ![g]

/-- A locally constant crossed homomorphism defines a degree-one cocycle. -/
def degreeOneCocycleOfCrossedHom (z : G → A) (hz : IsLocallyConstant z)
    (hmul : ∀ g h, z (g * h) = z g + A.ρ g (z h)) : cocycles A 1 :=
  (cochainsComplex A).cyclesMk
    (mkCochain A (fun v : Fin 1 → G => z (v 0)) (hz.comp_continuous (continuous_apply 0))) 2
    (by simp) (by
      apply cochainOf_injective
      refine (cochainOf_d (A := A) _).trans ?_
      funext v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv, inhomogeneousCochains_d_one_apply_vec, cochainOf_mkCochain]
      change A.ρ (v 0) (z (v 1)) - z (v 0 * v 1) + z (v 0) = 0
      rw [hmul]
      abel)

theorem degreeOneCocycleOfCrossedHom_value (z : G → A) (hz : IsLocallyConstant z)
    (hmul : ∀ g h, z (g * h) = z g + A.ρ g (z h)) (g : G) :
    degreeOneCocycleValue A (degreeOneCocycleOfCrossedHom A z hz hmul) g = z g := by
  have h : cocycleι A 1 (degreeOneCocycleOfCrossedHom A z hz hmul) =
      mkCochain A (fun v : Fin 1 → G => z (v 0)) (hz.comp_continuous (continuous_apply 0)) :=
    (cochainsComplex A).i_cyclesMk _ _ _ _
  change cochainOf A (cocycleι A 1 (degreeOneCocycleOfCrossedHom A z hz hmul)) ![g] = z g
  rw [h, cochainOf_mkCochain]
  rfl

/-- A degree-one cocycle class is zero exactly for a literal coboundary. -/
theorem degreeOneCocycle_zero_iff_boundary (z : cocycles A 1) :
    cohomologyπ A 1 z = 0 ↔ ∃ m : A, ∀ g, degreeOneCocycleValue A z g = A.ρ g m - m := by
  change ((cochainsComplex A).homologyπ 1).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨cochainOf A w Fin.elim0, fun g => ?_⟩
    have e := congrArg (fun c => cochainOf A c ![g]) hw
    rw [OrderTwo.cochainOf_d_zero] at e
    exact e.symm
  · rintro ⟨m, hm⟩
    refine ⟨mkCochain A (fun _ => m) (IsLocallyConstant.const m), ?_⟩
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv, OrderTwo.cochainOf_d_zero]
    exact (hm (v 0)).symm

#print axioms degreeOneCocycleOfCrossedHom_value
#print axioms degreeOneCocycle_zero_iff_boundary

end LiftingAudit
