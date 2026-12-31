module

public import DegreeOneCocycleModel
public import ClosedInertiaCohomologyDescent

@[expose] public section


/-! The crossed-homomorphism model of continuous degree-one cohomology,
with boundary relation given by the coefficient action. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh CategoryTheory

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1000000

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]

abbrev LocallyConstantCrossed (A : Rep.{0} k G) :=
  {z : G → A // IsLocallyConstant z ∧ ∀ g h, z (g * h) = z g + A.ρ g (z h)}

private abbrev classCocycle (z : LocallyConstantCrossed A) : cocycles A 1 :=
  degreeOneCocycleOfCrossedHom A z.1 z.2.1 z.2.2

private abbrev crossedClass (z : LocallyConstantCrossed A) : cohomology A 1 :=
  cohomologyπ A 1 (classCocycle A z)

/-- The setoid whose relation is the usual coboundary relation. -/
def crossedBoundarySetoid : Setoid (LocallyConstantCrossed A) := Setoid.ker (crossedClass A)

theorem crossedBoundaryRel_iff (x y : LocallyConstantCrossed A) :
    (crossedBoundarySetoid A).r x y ↔ ∃ m : A, ∀ g, x.1 g - y.1 g = A.ρ g m - m := by
  change cohomologyπ A 1 (classCocycle A x) = cohomologyπ A 1 (classCocycle A y) ↔ _
  rw [← sub_eq_zero, ← map_sub, degreeOneCocycle_zero_iff_boundary]
  have hvalue (g : G) : degreeOneCocycleValue A (classCocycle A x - classCocycle A y) g = x.1 g - y.1 g := by
    change cochainOf A (cocycleι A 1 (classCocycle A x - classCocycle A y)) ![g] = _
    rw [map_sub, OrderTwo.cochainOf_sub, Pi.sub_apply]
    exact congrArg₂ Sub.sub (degreeOneCocycleOfCrossedHom_value A x.1 x.2.1 x.2.2 g)
      (degreeOneCocycleOfCrossedHom_value A y.1 y.2.1 y.2.2 g)
  simp only [hvalue]

private theorem cocycleValues_locallyConstant (z : cocycles A 1) :
    IsLocallyConstant (degreeOneCocycleValue A z) :=
  (isLocallyConstant_cocycleFun A z).comp_continuous
    (continuous_pi fun i : Fin 1 => by fin_cases i; exact continuous_id)

private theorem cocycleValues_crossed (z : cocycles A 1) (g h : G) :
    degreeOneCocycleValue A z (g * h) = degreeOneCocycleValue A z g + A.ρ g (degreeOneCocycleValue A z h) := by
  have e := congrFun (d_cocycleι z) ![g, h]
  rw [inhomogeneousCochains_d_one_apply_vec, Pi.zero_apply] at e
  change A.ρ g (degreeOneCocycleValue A z h) - degreeOneCocycleValue A z (g * h) + degreeOneCocycleValue A z g = 0 at e
  exact (sub_eq_zero.mp (by convert e using 1; abel)).symm

private theorem crossedClass_surjective : Function.Surjective (crossedClass A) := by
  intro a
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 1 a
  let x : LocallyConstantCrossed A :=
    ⟨degreeOneCocycleValue A z, cocycleValues_locallyConstant A z, cocycleValues_crossed A z⟩
  have h : classCocycle A x = z := by
    apply cocycles_ext
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv]
    exact degreeOneCocycleOfCrossedHom_value A x.1 x.2.1 x.2.2 (v 0)
  exact ⟨x, congrArg (fun q => cohomologyπ A 1 q) h⟩

/-- The actual H¹ is the quotient of the explicit locally constant
crossed homomorphisms by the usual coboundary relation. -/
noncomputable def crossedQuotientEquivCohomology : Quotient (crossedBoundarySetoid A) ≃ cohomology A 1 := by
  let g : Quotient (crossedBoundarySetoid A) → cohomology A 1 := Quotient.lift (crossedClass A) (fun _ _ h => h)
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun _ _ h => Quotient.sound h)
  · intro y
    obtain ⟨z, rfl⟩ := crossedClass_surjective A y
    exact ⟨Quotient.mk (crossedBoundarySetoid A) z, rfl⟩

theorem crossedQuotientEquivCohomology_mk (x : LocallyConstantCrossed A) :
    crossedQuotientEquivCohomology A (Quotient.mk (crossedBoundarySetoid A) x) = crossedClass A x :=
  rfl

/-- Restriction of an actual degree-one cocycle preserves its prescribed
values by composition with the group homomorphism. -/
theorem degreeOneCocycleValue_restrict {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ψ : H →ₜ* G) (z : cocycles A 1) (h : H) :
    let B := Rep.res ψ.toMonoidHom A
    let _ : IsDiscreteRep B := isDiscreteRep_res_toMonoidHom ψ A
    degreeOneCocycleValue B (cocyclesMapAlong ψ.toMonoidHom ψ.continuous (𝟙 B) 1 z) h =
      degreeOneCocycleValue A z (ψ h) := by
  dsimp only
  let B := Rep.res ψ.toMonoidHom A
  let : IsDiscreteRep B := isDiscreteRep_res_toMonoidHom ψ A
  change cochainOf B (cocycleι B 1 (cocyclesMapAlong ψ.toMonoidHom ψ.continuous (𝟙 B) 1 z)) ![h] = _
  rw [cochainOf_cocycleι_cocyclesMapAlong]
  have he : (⇑ψ.toMonoidHom ∘ ![h]) = ![ψ h] := by
    funext i
    fin_cases i
    rfl
  change cochainOf A (cocycleι A 1 z) (⇑ψ.toMonoidHom ∘ ![h]) = _
  rw [he]

#print axioms crossedBoundaryRel_iff
#print axioms crossedQuotientEquivCohomology_mk
#print axioms degreeOneCocycleValue_restrict

end LiftingAudit
