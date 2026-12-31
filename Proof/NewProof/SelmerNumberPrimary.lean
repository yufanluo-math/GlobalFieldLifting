module

public import NewProof.SelmerPrimaryTame
public import NewProof.SelmerPrimaryPrime
public import NewProof.SelmerNumberArithmetic
public import NewProof.LocalPrimeData

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A single tame presentation at all finite places away from p
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
variable {M : Orientation K} {p : ℕ} [Fact p.Prime]
  (D : M.Presentations p) (hw : ∀ v h j, (D v h j).W.Normal)

def primary : PrimaryData M p where
  P v h := Primary.kernel (D v h IsAlgClosed.lift) p
  normal v h := Primary.normal (D v h IsAlgClosed.lift) (by unfold finInertia; infer_instance) (hw v h IsAlgClosed.lift) p
  prime v h := Primary.pro_prime_to (D v h IsAlgClosed.lift) (hw v h IsAlgClosed.lift) (norm_coprime v h)
  tame v h := Primary.tame (D v h IsAlgClosed.lift) (by
    simpa only [Orientation.frob,zpow_zero,mul_one] using M.unramified v (IsAlgClosed.lift : FinEmbedding (AlgebraicClosure K) v) 0) p
  inertia v h := Primary.inertia (D v h IsAlgClosed.lift) p

#print axioms primary
end NewProof.Selmer.Number
