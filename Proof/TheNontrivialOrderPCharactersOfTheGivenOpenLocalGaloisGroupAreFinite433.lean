module

public import DegreeOneFixedEvaluation
public import GroundTheory.ProfiniteCohomology.LocalClassFormation.FiniteVanishing

@[expose] public section

noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 750000
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] (H : OpenSubgroup Gal(Ω/F))
  (p : ℕ) [Fact p.Prime]
local notation "A" => Rep.trivial (ULift.{0} ℤ) (H:Subgroup Gal(Ω/F)) (ULift.{0} (ZMod p))
local notation "Chars" => {χ : (H:Subgroup Gal(Ω/F)) →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ χ ≠ 1}
include Ω in
/-- Finiteness on the actual open subgroup of the local absolute Galois
group, obtained from finite continuous H¹ with its trivial coefficients. -/
theorem theNontrivialOrderPCharactersOfTheGivenOpenLocalGaloisGroupAreFinite433
    (away : (p:F)≠0) : Finite (Chars) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : Finite (A) := inferInstanceAs (Finite (ULift.{0} (ZMod p)))
  let : Finite (cohomology (A) 1) := finite_cohomology_galois F Ω away H (A) (by
    intro x
    apply ULift.ext
    change p • x.down=0
    rw [nsmul_eq_mul, ZMod.natCast_self,zero_mul]) 1
  let values (χ : Chars) (g : H) : (A) := ULift.up (χ.val g).toAdd
  have lc (χ:Chars) : IsLocallyConstant (values χ) := χ.property.1.comp (fun a => ULift.up a.toAdd)
  have eqn (χ:Chars) (g h:H) : values χ (g*h)=values χ g+(A).ρ g (values χ h) :=
    congrArg (fun a : Multiplicative (ZMod p) => ULift.up a.toAdd) (χ.val.map_mul g h)
  let co (χ:Chars) := degreeOneCocycleOfCrossedHom (A) (values χ) (lc χ) (eqn χ)
  apply Finite.of_injective (fun χ:Chars => cohomologyπ (A) 1 (co χ))
  intro χ ψ same
  change cohomologyπ (A) 1 (co χ) = cohomologyπ (A) 1 (co ψ) at same
  have zero : cohomologyπ (A) 1 (co χ-co ψ)=0 := by rw [map_sub,same,sub_self]
  obtain ⟨a,da⟩ := (degreeOneCocycle_zero_iff_boundary (A) (co χ-co ψ)).mp zero
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  have diff := da g
  simp only [degreeOneCocycleValue, map_sub, OrderTwo.cochainOf_sub, Pi.sub_apply] at diff
  change degreeOneCocycleValue (A) (co χ) g-degreeOneCocycleValue (A) (co ψ) g=a-a at diff
  rw [sub_self] at diff
  have left := degreeOneCocycleOfCrossedHom_value (A) (values χ) (lc χ) (eqn χ) g
  have right := degreeOneCocycleOfCrossedHom_value (A) (values ψ) (lc ψ) (eqn ψ) g
  exact congrArg ULift.down (left.symm.trans ((sub_eq_zero.mp diff).trans right))
#print axioms theNontrivialOrderPCharactersOfTheGivenOpenLocalGaloisGroupAreFinite433
end LiftingAudit
