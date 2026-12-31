module

public import GroundTheory.ProfiniteCohomology.PoincareDuality.NsmulEqZeroOfNonemptyAddEquiv

@[expose] public section


/-! Evaluation at a single fixed vector is an equivariant contraction
of the actual dual representation, even with ramified primal action. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1

variable {k G : Type} [CommRing k] [Group G]
  (D A : Rep.{0} k G) (C : A) (hC : ∀ g : G, A.ρ g C = C)

def fixedVectorDualEval433 : dualRep D A ⟶ D :=
  Rep.ofHom ⟨dualEvalBilin D A C, fun σ => by
    apply LinearMap.ext
    intro b
    change ((dualRep D A).ρ σ b : A →ₗ[k] D) C = D.ρ σ (b C)
    rw [dualRep_ρ_apply, hC]⟩

@[simp] theorem fixedVectorDualEval_apply433 (b : dualRep D A) :
    (fixedVectorDualEval433 D A C hC).hom b = (b : A →ₗ[k] D) C := rfl

theorem fixedVectorDualEval_pairing433 {Z : Rep.{0} k G} (r : D ⟶ Z) (b : dualRep D A) :
    ((evalPairing D A) ≫ r).hom (C ⊗ₜ[k] b) = r.hom ((fixedVectorDualEval433 D A C hC).hom b) :=
  congrArg r.hom (evalPairing_tmul D A C (b : A →ₗ[k] D))

#print axioms fixedVectorDualEval_apply433
#print axioms fixedVectorDualEval_pairing433

end LiftingAudit
