module

public import NewProof.SelmerUnifiedAction
public import NewProof.SelmerUnifiedEvaluation
public import NewProof.TemporaryCartier
public import NewProof.SelmerFiniteDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Equivariance of the cyclic duality datum

The Cartier action on the dual over ℤ/p^j coincides with the
p-adic cyclotomic twist used in the common compact pairing.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Moving.Number
set_option maxRecDepth 7000
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 65000
variable {Γ Q M : Type} [Group Γ] [Group Q] [TopologicalSpace Q]
  {p j : ℕ} [Fact p.Prime] {σ : Q →* Γ} [AddCommGroup M] [Module (ZMod (p^j)) M]
  (ρ : Γ →* (M ≃ₗ[ZMod (p^j)] M)) (χ : Γ →* (ZMod (p^j))ˣ) (lc : IsLocallyConstant σ)
  (θ : Q →* ℤ_[p]ˣ) (eq : ∀ g, (χ (σ g)).val = PadicInt.toZModPow j (θ g).val)
local notation "A" => ZMod (p^j)

theorem embed_twist (u : ℤ_[p]ˣ) (a : A) :
    embed (p^j) (PadicInt.toZModPow j u.val * a) =
      cycloRep j u • embed (p^j) a := by
  rw [← map_nsmul,nsmul_eq_mul,cycloRep,ZMod.natCast_zmod_val]

omit [TopologicalSpace Q] in
include eq in
lemma equivariant (g : Q) (x : M) (y : M →ₗ[A] A) :
    embed (p^j) (transform ρ χ (σ g) y (ρ (σ g) x)) =
      cycloRep j (θ g) • embed (p^j) (y x) := by
  change embed (p^j) ((χ (σ g)).val * y (ρ (σ g)⁻¹ (ρ (σ g) x))) = _
  rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,eq,embed_twist]
  rfl

def twistedDual [Finite M] :
    FiniteDual (primal ρ lc) (cartier σ ρ χ lc) θ j where
  finiteT := inferInstanceAs (Finite M)
  finiteD := by
    change Finite (M →ₗ[A] A)
    exact Finite.of_injective _ LinearMap.coe_injective
  torsionT x := killed (p^j) (show M from x)
  torsionD y := killed (p^j) (show M →ₗ[A] A from y)
  e := cyclicPairing (p^j) M
  perfect := pairing_bijective
  twist := equivariant ρ χ θ eq

#print axioms twistedDual
end NewProof.Selmer.Unified
