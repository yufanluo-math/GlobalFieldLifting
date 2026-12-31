module

public import Unconditional.BrauerEvaluation

@[expose] public section


/-! Exact unramified normalization on the Brauer group of a local
field. This holds at every positive level m, without a prime-to-residue
characteristic restriction on m. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
variable (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
  (m : ℕ) [NeZero m]
local notation "Lu" => level F E m

theorem unramifiedRule : UnramifiedRule (inv F E) m := by
  intro z hf hz d hd
  letI := algebraicValuativeRel F E
  letI := algebraicTopology F E
  haveI := algebraicTopology_isValuativeTopology F E
  haveI := algebraicValuativeRel_valuativeExtension F E
  change QZ.toAddCircle (brauerInvZ F E (into F E (brauerRead F E
    (fun g h => z (deg F E m g) (deg F E m h))))) = _
  rw [lifted F E m z hf hz,brauerInvZ_cohomologyULiftIntAddEquiv]
  let n : ℕ+ := ⟨m,NeZero.pos m⟩
  rw [brauerInv_brauerInflation F E n,unramifiedLevelInv_apply]
  rw [h2GalUnitsAddEquiv_H2_class,AddEquiv.apply_symm_apply]
  exact evaluation F E m z hf hz d hd

#print axioms unramifiedRule
end GlobalProof.FF.Brauer
end
