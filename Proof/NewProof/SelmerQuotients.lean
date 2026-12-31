module

public import NewProof.SelmerActual
public import SeedRootPowerLayers

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Exact sequences of actual lattice quotients

The lower actions can come from one finite approximation at precision
2W−1. The construction needs no integral Galois lift.
-/

noncomputable section
namespace NewProof.Selmer
open LiftingAudit.SeedRootPowerLayers

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {π : R} {i j k W : ℕ}

def incl (π : R) {i k : ℕ} (ik : i ≤ k) :
    PowerLayer (V := V) π i →ₗ[R] PowerLayer (V := V) π k :=
  (powerLattice π i).liftQ ((layerProjection π k).comp (π ^ (k-i) • LinearMap.id)) (by
    rintro _ ⟨x,rfl⟩
    change layerProjection π k (π ^ (k-i) • π ^ i • x) = 0
    rw [smul_smul,← pow_add,Nat.sub_add_cancel ik]
    exact (layerProjection_eq_zero_iff π k _).mpr ⟨x,rfl⟩)

lemma incl_mk (ik : i ≤ k) (x : V) :
    incl π ik (layerProjection π i x) = layerProjection π k (π ^ (k-i) • x) := rfl

lemma incl_injective [IsDomain R] [Module.IsTorsionFree R V] (hπ : π ≠ 0) (ik : i ≤ k) :
    Function.Injective (incl (V := V) π ik) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := layerProjection_surjective π i x
  rw [LinearMap.mem_ker, incl_mk, layerProjection_eq_zero_iff] at hx
  obtain ⟨z,hz⟩ := hx
  have hz' : π ^ (k-i) • π ^ i • z = π ^ (k-i) • y := by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel ik]
    exact hz
  exact (Submodule.mem_bot R).mpr ((layerProjection_eq_zero_iff π i y).mpr
    ⟨z, smul_right_injective V (pow_ne_zero _ hπ) hz'⟩)

lemma red_surjective (π : R) (jk : j ≤ k) :
    Function.Surjective (layerReduction (V := V) π jk) := by
  intro x
  obtain ⟨y,rfl⟩ := layerProjection_surjective π j x
  exact ⟨layerProjection π k y,rfl⟩

lemma quotient_exact (π : R) (e : i+j=k) :
    Function.Exact (incl (V := V) π (show i ≤ k by omega))
      (layerReduction π (show j ≤ k by omega)) := by
  intro x
  constructor
  · obtain ⟨x,rfl⟩ := layerProjection_surjective π k x
    rw [layerReduction_apply_projection,layerProjection_eq_zero_iff]
    rintro ⟨y,rfl⟩
    refine ⟨layerProjection π i y, ?_⟩
    rw [incl_mk,show k-i=j by omega]
  · rintro ⟨x,rfl⟩
    obtain ⟨x,rfl⟩ := layerProjection_surjective π i x
    rw [incl_mk,layerReduction_apply_projection,layerProjection_eq_zero_iff, show k-i=j by omega]
    exact ⟨x,rfl⟩

lemma incl_red (ik : i ≤ k) (x : PowerLayer (V := V) π k) :
    incl π ik (layerReduction π ik x) = π ^ (k-i) • x := by
  obtain ⟨x,rfl⟩ := layerProjection_surjective π k x
  rw [layerReduction_apply_projection,incl_mk,map_smul]

lemma layer_killed (π : R) (j : ℕ) (x : PowerLayer (V := V) π j) :
    π ^ j • x = 0 := by
  obtain ⟨x,rfl⟩ := layerProjection_surjective π j x
  rw [← map_smul,layerProjection_eq_zero_iff]
  exact ⟨x,rfl⟩

#print axioms quotient_exact
#print axioms incl_injective
#print axioms incl_red
end NewProof.Selmer
