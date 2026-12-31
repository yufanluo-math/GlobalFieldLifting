module

public import NewProof.SelmerUnifiedAction
public import NewProof.SelmerCompactThird
public import NewProof.TemporaryThird

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar localization in degree three

The comparison only curries continuous cochains and takes quotients.
It keeps the real local H³ factors, including their dyadic torsion.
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

open Standard.Compact
variable [IsTopologicalGroup Q]
  {I : Type} {L : I → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  (loc : ∀ i, L i →* Q) (hloc : ∀ i, Continuous (loc i))
  [TopologicalSpace (ZMod m)] [DiscreteTopology (ZMod m)]
  (ω : Q →* (ZMod m)ˣ) (hω : IsLocallyConstant ω)

theorem scalar_high
    (ht : H3Injective loc hloc (primal (unitRep m) hω) (continuousAction (unitRep m) hω))
    (x : scalarH3 ω) (hx : ∀ i, restrictH3 ω (loc i) (hloc i) x = 0) :
    x = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mkQ_surjective (scalarBoundaries₃ ω) x
  let z : C3 Q A := ⟨fun y => c.val y.1 y.2.1 y.2.2,c.property.1.continuous⟩
  obtain ⟨a,ha⟩ := ht z c.property.2 (by
    intro i
    have e : (scalarBoundaries₃ _).mkQ (restrictCycles₃ ω (loc i) (hloc i) c) = 0 := hx i
    obtain ⟨b,hb,eb⟩ := (Submodule.Quotient.mk_eq_zero _).mp e
    refine ⟨⟨Function.uncurry b,hb.continuous⟩,?_⟩
    apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact eb g h k)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨fun g h => a (g,h),(IsLocallyConstant.of_discrete (id : A → A)).comp_continuous a.continuous,?_⟩
  intro g h k
  exact DFunLike.congr_fun ha (g,h,k)

#print axioms scalar_high
end NewProof.Selmer.Unified
