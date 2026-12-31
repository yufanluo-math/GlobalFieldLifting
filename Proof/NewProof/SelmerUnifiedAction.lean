module

public import NewProof.TemporaryConeInflation
public import NewProof.SelmerUnifiedDigits

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Finite quotient actions in the common cohomology complex

No continuity structure on the finite quotient is necessary.
The quotient map is locally constant.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia Standard
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxRecDepth 7000
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 65000
variable {Γ Q M : Type} [Group Γ] [Group Q] [TopologicalSpace Q]
  {p m : ℕ} {σ : Q →* Γ} [AddCommGroup M] [Module (ZMod m) M]
  (ρ : Γ →* (M ≃ₗ[ZMod m] M)) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m

abbrev primal : Action A Q where
  M := ModuleCat.of A M
  act := ρ.comp σ
  lc x := lc.comp (fun g => ρ g x)

def unitRep (m : ℕ) : (ZMod m)ˣ →* (ZMod m ≃ₗ[ZMod m] ZMod m) where
  toFun u :=
    { toFun := fun x => u.val * x
      invFun := fun x => (u⁻¹).val * x
      map_add' := mul_add u.val
      map_smul' := fun r x => mul_left_comm _ _ _
      left_inv := fun x => by dsimp only; rw [← mul_assoc,Units.inv_mul,one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc,Units.mul_inv,one_mul] }
  map_one' := LinearEquiv.ext fun x => one_mul x
  map_mul' u v := LinearEquiv.ext fun x => mul_assoc u.val v.val x

lemma primal_continuous [TopologicalSpace M] [DiscreteTopology M] :
    Continuous (fun x : Q × M => (primal ρ lc).act x.1 x.2) :=
  continuousAction ρ lc

#print axioms primal_continuous
#print axioms unitRep
end NewProof.Selmer.Unified
