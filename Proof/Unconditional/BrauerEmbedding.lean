module

public import Unconditional.BrauerCycles
public import GroundTheory.ProfiniteCohomology.LocalClassFormation.CupSymbolSep

@[expose] public section


/-! The local Brauer invariant on the factor-set quotient. The scalar
change from ULift ℤ to ℤ preserves representatives of every class. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.LocalField
variable (F E : Type) [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
local notation "Au" => galUnitsZ F E

def quotient : Additive (brauerCycles F E) →+ BrauerAt F E :=
  AddMonoidHom.mk' (fun z => Additive.ofMul (QuotientGroup.mk' (brauerBoundaries F E) z.toMul))
    (fun x y => congrArg Additive.ofMul (map_mul (QuotientGroup.mk' _) x.toMul y.toMul))

omit [IsSepClosure F E] in
theorem quotient_onto : Function.Surjective (quotient F E) := by
  intro x
  obtain ⟨z,h⟩ := QuotientGroup.mk'_surjective (brauerBoundaries F E) x.toMul
  exact ⟨Additive.ofMul z,congrArg Additive.ofMul h⟩

def readCycle : Additive (brauerCycles F E) →+ cohomology Au 2 :=
  AddMonoidHom.mk' (fun z => (cohomologyπ Au 2).hom (asCycle z.toMul))
    (fun x y => by
      change (cohomologyπ Au 2).hom (asCycle (x.toMul*y.toMul)) = _
      rw [asCycle_mul,map_add])

theorem readCycle_zero (z : Additive (brauerCycles F E)) :
    readCycle F E z = 0 ↔ quotient F E z = 0 :=
  (asCycle_zero z.toMul).trans (QuotientGroup.eq_one_iff _).symm

theorem descends : ∃ f : BrauerAt F E →+ cohomology Au 2,
    ∀ z, f (quotient F E z) = readCycle F E z :=
  NewProof.Selmer.Standard.Compact.through_quotient (X:=Additive (brauerCycles F E))
    (Y:=BrauerAt F E) (A:=cohomology Au 2) (quotient F E) (quotient_onto F E)
    (readCycle F E) (fun z => (readCycle_zero F E z).mpr)

def into : BrauerAt F E →+ cohomology Au 2 := (descends F E).choose

theorem into_injective : Function.Injective (into F E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z,rfl⟩ := quotient_onto F E x
  rw [into,(descends F E).choose_spec]
  exact (readCycle_zero F E z).mp

theorem into_read (z : TwoUnits F E) (hz : z ∈ brauerCycles F E) :
    into F E (brauerRead F E z) = cohomologyπ Au 2 (asCycle ⟨z,hz⟩) := by
  rw [brauerRead_cycle F E z hz]
  exact (descends F E).choose_spec (Additive.ofMul ⟨z,hz⟩)

theorem into_read_ulift (z : TwoUnits F E) (hz : z ∈ brauerCycles F E)
    (c : cocycles (galUnits.{0} F E) 2)
    (hc : ∀ v : Fin 2 → Gal(E/F), cochainOf _ (cocycleι _ 2 c) v =
      Additive.ofMul (z (v 0) (v 1))) :
    into F E (brauerRead F E z) =
      cohomologyULiftIntAddEquiv (galUnits.{0} F E) 2 (cohomologyπ _ 2 c) := by
  rw [into_read F E z hz]
  symm
  exact cohomologyULiftIntAddEquiv_cohomologyπ (galUnits.{0} F E) c
    (asCycle ⟨z,hz⟩) (funext fun v => (asCycle_apply ⟨z,hz⟩ v).trans (hc v).symm)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

def inv : BrauerAt F E →+ RationalCircle :=
  QZ.toAddCircle.toAddMonoidHom.comp ((brauerInvZOfIsSepClosure F E).comp (into F E))

theorem inv_injective : Function.Injective (inv F E) :=
  QZ.toAddCircle.injective.comp
    ((brauerInvZOfIsSepClosure_bijective F E).1.comp (into_injective F E))

theorem inv_read (z : TwoUnits F E) (hz : z ∈ brauerCycles F E) :
    inv F E (brauerRead F E z) = QZ.toAddCircle
      (brauerInvZOfIsSepClosure F E (cohomologyπ Au 2 (asCycle ⟨z,hz⟩))) :=
  congrArg (fun x => QZ.toAddCircle (brauerInvZOfIsSepClosure F E x)) (into_read F E z hz)

theorem inv_read_ulift (z : TwoUnits F E) (hz : z ∈ brauerCycles F E)
    (c : cocycles (galUnits.{0} F E) 2)
    (hc : ∀ v : Fin 2 → Gal(E/F), cochainOf _ (cocycleι _ 2 c) v =
      Additive.ofMul (z (v 0) (v 1))) :
    inv F E (brauerRead F E z) = QZ.toAddCircle (brauerInvZOfIsSepClosure F E
      (cohomologyULiftIntAddEquiv (galUnits.{0} F E) 2 (cohomologyπ _ 2 c))) :=
  congrArg (fun x => QZ.toAddCircle (brauerInvZOfIsSepClosure F E x))
    (into_read_ulift F E z hz c hc)

#print axioms inv_injective
#print axioms inv_read_ulift
end GlobalProof.FF.Brauer
end
