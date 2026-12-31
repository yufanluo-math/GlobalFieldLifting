module

public import Unconditional.BrauerEmbedding
public import GroundTheory.ProfiniteCohomology.LocalTateDuality.MainDefs

@[expose] public section


/-! Recover a factor set from a continuous cocycle. In these coordinates
the Brauer invariant is an isomorphism and is exactly the functional
appearing in the local Tate pairing. -/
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
local notation "Gu" => Gal(E/F)

theorem closed_of_ulift (z : TwoUnits F E) (c : cocycles (galUnits.{0} F E) 2)
    (hc : ∀ v : Fin 2 → Gu, cochainOf _ (cocycleι _ 2 c) v =
      Additive.ofMul (z (v 0) (v 1))) :
    z ∈ brauerCycles F E := by
  constructor
  · have ht : Continuous (fun t : Gu × Gu => (![t.1,t.2] : Fin 2 → Gu)) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    have eq : Function.uncurry z = Additive.toMul ∘
        cochainOf (galUnits.{0} F E) (cocycleι (galUnits.{0} F E) 2 c) ∘ (fun t : Gu × Gu => (![t.1,t.2] : Fin 2 → Gu)) := by
      funext t
      exact congrArg Additive.toMul (hc ![t.1,t.2]).symm
    rw [eq]
    exact ((isLocallyConstant_cochainOf _).comp_continuous ht).comp Additive.toMul
  · intro g h j
    have hh := OrderTwo.cocycle_two (galUnits.{0} F E) c g h j
    rw [hc,hc,hc,hc,sub_eq_zero,sub_add_eq_add_sub,sub_eq_iff_eq_add] at hh
    exact congrArg Additive.toMul hh.symm

theorem into_surjective : Function.Surjective (into F E) := by
  intro x
  obtain ⟨t,rfl⟩ := (cohomologyULiftIntAddEquiv (galUnits.{0} F E) 2).surjective x
  obtain ⟨c,rfl⟩ := cohomologyπ_surjective (galUnits.{0} F E) 2 t
  let z : TwoUnits F E := fun g h =>
    (cochainOf (galUnits.{0} F E) (cocycleι (galUnits.{0} F E) 2 c) ![g,h] : Additive Eˣ).toMul
  have hc (v : Fin 2 → Gu) :
      cochainOf _ (cocycleι _ 2 c) v = Additive.ofMul (z (v 0) (v 1)) := by
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    exact congrArg (cochainOf _ (cocycleι _ 2 c)) hv
  exact ⟨brauerRead F E z,into_read_ulift F E z (closed_of_ulift F E z c hc) c hc⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem inv_bijective : Function.Bijective (inv F E) :=
  QZ.toAddCircle.bijective.comp
    ((brauerInvZOfIsSepClosure_bijective F E).comp ⟨into_injective F E,into_surjective F E⟩)

theorem trace_of_ulift (z : TwoUnits F E) (c : cocycles (galUnits.{0} F E) 2)
    (hc : ∀ v : Fin 2 → Gu, cochainOf _ (cocycleι _ 2 c) v =
      Additive.ofMul (z (v 0) (v 1))) :
    QZ.toAddCircle (brauerInvOfIsSepClosure F E (cohomologyπ _ 2 c)) =
      inv F E (brauerRead F E z) := by
  rw [inv_read_ulift F E z (closed_of_ulift F E z c hc) c hc]
  letI := algebraicValuativeRel F E
  letI := algebraicTopology F E
  haveI := algebraicTopology_isValuativeTopology F E
  haveI := algebraicValuativeRel_valuativeExtension F E
  exact congrArg QZ.toAddCircle (brauerInvZ_cohomologyULiftIntAddEquiv F E _).symm

#print axioms inv_bijective
#print axioms trace_of_ulift
end GlobalProof.FF.Brauer
end
