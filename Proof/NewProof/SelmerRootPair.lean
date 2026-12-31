module

public import NewProof.SelmerLines
public import NewProof.SelmerEvaluation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The framed root and its transpose on the literal layers
-/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers
open LiftingAudit.ElementaryRootConjugation LiftingAudit.ElementaryRootJointTests
open LiftingAudit.SelmerRootDepthWitness

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  {i c : n} (π : R) (j : ℕ) (hic : i ≠ c) (g : SpecialLinearGroup n R)

def rootPair : SplitPair (rootLine π j hic g) (beta π j hic g) where
  r := scalarEval π j (opposite i c g)
  d := coefficientLine π j (opposite i c g)
  ri := line_split π j (opposite_root hic g)
  bd := line_split π j (f := dualFrameEvaluation (LinearEquiv.refl R (DualLattice n R)) hic g)
    (opposite_root hic g)

lemma root_adjoint (x : TLayer n R π j) (y : DLayer n R π j) :
    evaluation π j ((rootPair π j hic g).primal x) y =
    evaluation π j x ((rootPair π j hic g).dual y) := by
  obtain ⟨x,rfl⟩ := layerProjection_surjective π j x
  obtain ⟨y,rfl⟩ := layerProjection_surjective π j y
  change Ideal.Quotient.mk _ (y (opposite i c g x • conjugateRoot hic g)) =
    Ideal.Quotient.mk _ (y (conjugateRoot hic g) * opposite i c g x)
  rw [map_smul,smul_eq_mul,mul_comm]

#print axioms rootPair
#print axioms root_adjoint
end NewProof.Selmer
