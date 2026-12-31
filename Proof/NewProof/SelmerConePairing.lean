module

public import NewProof.SelmerCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite duality on the compact cone. -/

noncomputable section
set_option maxHeartbeats 24000000
namespace NewProof.Selmer
open ContinuousRingLowDegree ContinuousCompactObstruction NewProof.ConeClass

variable (R G M V : Type) [CommRing R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (L : V → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (ρ : G →* (M ≃ₗ[R] M)) (hρ : Continuous (fun p : G × M => ρ p.1 p.2))

local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩


variable (Z : ∀ v, Submodule R (Z1 R (L v) M (localAction R G M V L loc ρ v) (continuous_localAction R G M V L loc hloc ρ hρ v)))


variable [Fintype V]

/-- Perfection of compact duality with the local transpose rule.
The tests include localization of y. -/
structure ConePairing (B : Type) [AddCommGroup B] [Module R B] (dual : Set B) where
  pair : H2c R G M V L loc hloc ρ hρ →+ B →+ RationalCircle
  balanced : ∀ (r : R) x y, pair (r • x) y = pair x (r • y)
  perfect : Function.Surjective pair.flip
  test : ∀ v, Z v →+ B →+ RationalCircle
  transpose : ∀ z y, pair (localMap R G M V L loc hloc ρ hρ Z z) y = 0 ↔ ∑ v, test v (z v) y = 0
  selmer : ∀ y, y ∈ dual ↔ ∀ v z, test v z y = 0

theorem ConePairing.mem {B : Type} [AddCommGroup B] [Module R B] {dual : Set B}
    (P : ConePairing R G M V L loc hloc ρ hρ Z B dual)
    (x : H2c R G M V L loc hloc ρ hρ) (h : ∀ y ∈ dual, P.pair x y = 0) :
    x ∈ (localMap R G M V L loc hloc ρ hρ Z).range :=
  local_range_of_annihilator (localMap R G M V L loc hloc ρ hρ Z) P.pair P.perfect
    P.test P.transpose x (fun y hy => h y ((P.selmer y).mpr hy))

#print axioms ConePairing.mem
end NewProof.Selmer
