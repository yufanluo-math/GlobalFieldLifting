module

public import DegreeOneCocycleModel
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.BaseDefs

@[expose] public section


/-! Evaluate actual degree-one cohomology when the coefficient action is
trivial. Two normalized scalar characters and the expected cardinality
give the two local coordinates. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 850000

variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]

private def cocycleEvaluate (g : G) : cocycles A 1 →+ A where
  toFun z := degreeOneCocycleValue A z g
  map_zero' := by
    change cochainOf A (cocycleι A 1 (0 : cocycles A 1)) ![g] = 0
    rw [map_zero, cochainOf_zero, Pi.zero_apply]
  map_add' a b := by
    change cochainOf A (cocycleι A 1 (a + b)) ![g] =
      cochainOf A (cocycleι A 1 a) ![g] + cochainOf A (cocycleι A 1 b) ![g]
    rw [map_add, cochainOf_add, Pi.add_apply]

variable (htrivial : ∀ g a, A.ρ g a = a)

include htrivial in
private theorem cocycleEvaluate_kills_boundaries (g : G) :
    (cohomologyπ A 1).hom.toAddMonoidHom.ker ≤ (cocycleEvaluate A g).ker := by
  intro z hz
  have hzero : cohomologyπ A 1 z = 0 := hz
  obtain ⟨b, hb⟩ := (degreeOneCocycle_zero_iff_boundary A z).mp hzero
  change degreeOneCocycleValue A z g = 0
  rw [hb, htrivial, sub_self]

/-- The value at a group element of a trivial-action degree-one class. -/
def trivialDegreeOneEvaluate (g : G) : cohomology A 1 →+ A :=
  descendAlong (cohomologyπ A 1).hom (cohomologyπ_surjective A 1)
    (cocycleEvaluate A g) (cocycleEvaluate_kills_boundaries A htrivial g)

theorem trivialDegreeOneEvaluate_mk (g : G) (z : cocycles A 1) :
    trivialDegreeOneEvaluate A htrivial g (cohomologyπ A 1 z) = degreeOneCocycleValue A z g :=
  descendAlong_apply _ _ _ _ z

section Two

variable {n : ℕ} [Module (ZMod n) A]
  (φ τ : G) (u r : G → ZMod n)
  (hu : IsLocallyConstant u) (hr : IsLocallyConstant r)
  (huHom : ∀ g h, u (g * h) = u g + u h) (hrHom : ∀ g h, r (g * h) = r g + r h)
  (huφ : u φ = 1) (huτ : u τ = 0) (hrφ : r φ = 0) (hrτ : r τ = 1)

include hu hr huHom hrHom huφ huτ hrφ hrτ in
theorem trivialDegreeOnePair_surjective :
    Function.Surjective ((trivialDegreeOneEvaluate A htrivial φ).prod (trivialDegreeOneEvaluate A htrivial τ)) := by
  rintro ⟨a, b⟩
  let f (g : G) : A := u g • a + r g • b
  have hfc : IsLocallyConstant f := hu.comp₂ hr (fun x y => x • a + y • b)
  have hfm (g h : G) : f (g * h) = f g + A.ρ g (f h) := by
    change u (g * h) • a + r (g * h) • b = (u g • a + r g • b) + A.ρ g (u h • a + r h • b)
    rw [huHom, hrHom, htrivial, add_smul, add_smul]
    abel
  let z := degreeOneCocycleOfCrossedHom A f hfc hfm
  refine ⟨cohomologyπ A 1 z, ?_⟩
  apply Prod.ext
  · change trivialDegreeOneEvaluate A htrivial φ (cohomologyπ A 1 z) = a
    rw [trivialDegreeOneEvaluate_mk]
    change degreeOneCocycleValue A (degreeOneCocycleOfCrossedHom A f hfc hfm) φ = a
    rw [degreeOneCocycleOfCrossedHom_value]
    change u φ • a + r φ • b = a
    rw [huφ, hrφ, one_smul, zero_smul, add_zero]
  · change trivialDegreeOneEvaluate A htrivial τ (cohomologyπ A 1 z) = b
    rw [trivialDegreeOneEvaluate_mk]
    change degreeOneCocycleValue A (degreeOneCocycleOfCrossedHom A f hfc hfm) τ = b
    rw [degreeOneCocycleOfCrossedHom_value]
    change u τ • a + r τ • b = b
    rw [huτ, hrτ, zero_smul, one_smul, zero_add]

include hu hr huHom hrHom huφ huτ hrφ hrτ in
/-- The two prescribed group elements give actual cohomology coordinates. -/
def trivialDegreeOnePairEquiv [Finite (cohomology A 1)]
    (hcard : Nat.card (cohomology A 1) = Nat.card A * Nat.card A) : cohomology A 1 ≃+ A × A :=
  AddEquiv.ofBijective ((trivialDegreeOneEvaluate A htrivial φ).prod (trivialDegreeOneEvaluate A htrivial τ))
    ((trivialDegreeOnePair_surjective A htrivial φ τ u r hu hr huHom hrHom huφ huτ hrφ hrτ).bijective_of_nat_card_le
      (by rw [Nat.card_prod, hcard]))

end Two

#print axioms trivialDegreeOneEvaluate_mk
#print axioms trivialDegreeOnePairEquiv

end LiftingAudit
