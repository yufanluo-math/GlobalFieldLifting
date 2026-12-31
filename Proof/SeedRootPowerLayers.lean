module

public import IntrinsicResidualImage
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


noncomputable section

namespace LiftingAudit.SeedRootPowerLayers

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The actual submodule `π ^ n V`. -/
def powerLattice (π : R) (n : ℕ) : Submodule R V :=
  LinearMap.range (π ^ n • (LinearMap.id : V →ₗ[R] V))

abbrev PowerLayer (π : R) (n : ℕ) := V ⧸ (powerLattice π n : Submodule R V)

def layerProjection (π : R) (n : ℕ) : V →ₗ[R] PowerLayer (V := V) π n :=
  (powerLattice π n).mkQ

theorem layerProjection_surjective (π : R) (n : ℕ) :
    Function.Surjective (layerProjection (V := V) π n) :=
  (powerLattice π n).mkQ_surjective

theorem layerProjection_eq_zero_iff (π : R) (n : ℕ) (x : V) :
    layerProjection π n x = 0 ↔ ∃ y : V, π ^ n • y = x :=
  Submodule.Quotient.mk_eq_zero _

theorem layerProjection_eq_iff (π : R) (n : ℕ) (x y : V) :
    layerProjection π n x = layerProjection π n y ↔ ∃ z : V, π ^ n • z = x - y := by
  rw [← sub_eq_zero, ← map_sub, layerProjection_eq_zero_iff]

theorem powerLattice_le (π : R) {m n : ℕ} (h : m ≤ n) :
    (powerLattice π n : Submodule R V) ≤ powerLattice π m := by
  rintro _ ⟨z, rfl⟩
  refine ⟨π ^ (n - m) • z, ?_⟩
  change π ^ m • π ^ (n - m) • z = π ^ n • z
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]

def layerReduction (π : R) {m n : ℕ} (h : m ≤ n) :
    PowerLayer (V := V) π n →ₗ[R] PowerLayer (V := V) π m :=
  (powerLattice π n).mapQ (powerLattice π m) LinearMap.id (powerLattice_le π h)

theorem layerReduction_apply_projection (π : R) {m n : ℕ} (h : m ≤ n) (x : V) :
    layerReduction π h (layerProjection π n x) = layerProjection π m x := rfl

/-- The kernel of reduction is exactly the image of multiplication
by its target power on the source quotient. -/
theorem ker_layerReduction (π : R) {m n : ℕ} (h : m ≤ n) :
    LinearMap.ker (layerReduction (V := V) π h) =
      LinearMap.range (π ^ m • (LinearMap.id : PowerLayer (V := V) π n →ₗ[R] PowerLayer π n)) := by
  ext x
  obtain ⟨y, rfl⟩ := layerProjection_surjective π n x
  rw [LinearMap.mem_ker, layerReduction_apply_projection, layerProjection_eq_zero_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨layerProjection π n z, (map_smul (layerProjection π n) _ _).symm⟩
  · rintro ⟨z, hz⟩
    have hz' : π ^ m • z = layerProjection π n y := hz
    apply (layerProjection_eq_zero_iff π m y).mp
    rw [← layerReduction_apply_projection π h y, ← hz', map_smul]
    obtain ⟨u, rfl⟩ := layerProjection_surjective π n z
    rw [layerReduction_apply_projection, ← map_smul]
    exact (layerProjection_eq_zero_iff π m _).mpr ⟨u, rfl⟩

/-- Multiplication by `π ^ b` from the first layer into layer
`b + 1`, with its actual formula on representatives. -/
def firstLayerInclusion (π : R) (b : ℕ) :
    PowerLayer (V := V) π 1 →ₗ[R] PowerLayer (V := V) π (b + 1) :=
  (powerLattice π 1).liftQ ((layerProjection π (b + 1)).comp (π ^ b • LinearMap.id)) <| by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply (layerProjection_eq_zero_iff π (b + 1) _).mpr
    refine ⟨y, ?_⟩
    change π ^ (b + 1) • y = π ^ b • π ^ 1 • y
    rw [pow_add, mul_smul]

theorem firstLayerInclusion_apply_projection (π : R) (b : ℕ) (x : V) :
    firstLayerInclusion π b (layerProjection π 1 x) =
      layerProjection π (b + 1) (π ^ b • x) := rfl

theorem firstLayerInclusion_injective [IsDomain R] [Module.IsTorsionFree R V]
    {π : R} (hπ : π ≠ 0) (b : ℕ) :
    Function.Injective (firstLayerInclusion (V := V) π b) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := layerProjection_surjective π 1 x
  rw [LinearMap.mem_ker, firstLayerInclusion_apply_projection, layerProjection_eq_zero_iff] at hx
  obtain ⟨z, hz⟩ := hx
  rw [pow_add, mul_smul] at hz
  exact (Submodule.mem_bot R).mpr ((layerProjection_eq_zero_iff π 1 _).mpr
    ⟨z, smul_right_injective V (pow_ne_zero b hπ) hz⟩)

theorem smul_top_layer_eq_firstLayerInclusion (π : R) (b : ℕ) (x : PowerLayer (V := V) π (b + 1)) :
    π ^ b • x = firstLayerInclusion π b (layerReduction π (Nat.le_add_left 1 b) x) := by
  obtain ⟨v, rfl⟩ := layerProjection_surjective π (b + 1) x
  rw [layerReduction_apply_projection, firstLayerInclusion_apply_projection, map_smul]

#print axioms ker_layerReduction
#print axioms firstLayerInclusion_injective

end LiftingAudit.SeedRootPowerLayers
