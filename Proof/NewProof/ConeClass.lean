module

public import ContinuousCompactObstruction

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Continuous compact cohomology in degree two. Local modifications
are not factored out in this quotient. -/
noncomputable section
namespace NewProof.ConeClass
open ContinuousCompactObstruction ContinuousRingLowDegree
set_option linter.unusedSectionVars false

variable (R G M V : Type) [CommRing R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (L : V → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (ρ : G →* (M ≃ₗ[R] M)) (hρ : Continuous (fun p : G × M => ρ p.1 p.2))

local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩

abbrev H2c := CompactZ2 R G M V L loc hloc ρ hρ ⧸
  LinearMap.range (boundary R G M V L loc hloc ρ hρ)

abbrev cl : CompactZ2 R G M V L loc hloc ρ hρ →ₗ[R] H2c R G M V L loc hloc ρ hρ :=
  (LinearMap.range (boundary R G M V L loc hloc ρ hρ)).mkQ

theorem cl_bdy (x : CompactOne G M V) :
    cl R G M V L loc hloc ρ hρ (boundary R G M V L loc hloc ρ hρ x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

#print axioms cl_bdy
end NewProof.ConeClass
end
