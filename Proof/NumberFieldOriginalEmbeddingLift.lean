module

public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section


/-! Reframing on the given intermediate field extends to the original
normal ambient field. -/

namespace LiftingAudit

set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 200000

theorem numberField_original_embedding_lift_restricts
    {K E C : Type*} [Field K] [Field E] [Field C] [Algebra K E] [Algebra K C] [Normal K E]
    (B : IntermediateField K E) (a : B ≃ₐ[K] B) (ι : E →ₐ[K] C) :
    (ι.comp (a.liftNormal E).toAlgHom).comp B.val = (ι.comp B.val).comp a.toAlgHom := by
  apply AlgHom.ext
  intro x
  exact congrArg ι (a.liftNormal_commutes E x)

#print axioms numberField_original_embedding_lift_restricts

end LiftingAudit
