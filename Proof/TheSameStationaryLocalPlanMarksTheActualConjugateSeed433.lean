module

public import FiniteSeedConjugacyTransportsTheOriginalStationaryFamily433
public import PrincipalTraceZeroRep
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


noncomputable section

namespace LiftingAudit

open IsLocalRing Matrix GroundTheory.ProfCoh

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

variable {O I H F : Type} [CommRing O] [IsLocalRing O] [Fintype I] [DecidableEq I]
  [Group H] [Group F] [TopologicalSpace H] [TopologicalSpace O] [IsTopologicalRing O]
  (π : O)

local notation "lev" j:arg => principalIntegralMatrixLevel433 (ι := I) π j
local notation "T" => principalTraceZero I O

omit [IsLocalRing O] [TopologicalSpace H] [TopologicalSpace O] [IsTopologicalRing O] in
private theorem reframeIntegralLocalAdjoint433 (B : GL I O) (ρ : H →* GL I O) (g : H) (x : T) :
    (traceZeroRep (reframeIntegralLocalRepresentation433 B ρ)).ρ g (traceZeroConjugation B x) =
      traceZeroConjugation B ((traceZeroRep ρ).ρ g x) := by
  let act := (traceZeroRep (MonoidHom.id (GL I O))).ρ
  have equality : reframeIntegralLocalRepresentation433 B ρ g * B = B * ρ g := by
    change B * ρ g * B⁻¹ * B = _
    rw [mul_assoc (B * ρ g), inv_mul_cancel, mul_one]
  have actions := congrArg act equality
  rw [map_mul, map_mul] at actions
  exact DFunLike.congr_fun actions x

/-- The finite conjugator is lifted in the given ring, making the
integral center mark the literal restriction of the given global seed.
The same change of frame simultaneously transports the entire family,
the same-rank saturated integral lattice and all buffered corrections. -/
theorem theSameStationaryLocalPlan_marksTheActualConjugateSeed433
    (hπ : π ∈ maximalIdeal O) (N R bound : ℕ) (positive : 1 ≤ N)
    (place : H →* F) (seed : F →* GL I (PrincipalAdicQuotient π N))
    (center : H →* GL I O) (family : Set (H →* GL I O))
    (Z : Submodule O (H → T)) (C : GL I (PrincipalAdicQuotient π N))
    (conjRead : ∀ g, seed (place g) = C * (lev N) (center g) * C⁻¹)
    (inside : center ∈ family)
    (members : ∀ σ ∈ family, Continuous σ ∧
      GeneralLinearGroup.det.comp σ = GeneralLinearGroup.det.comp center)
    (saturated : ∀ a : O, a ≠ 0 → ∀ z : H → T, a • z ∈ Z ↔ z ∈ Z)
    (boundaries : ∀ y, (fun g => (traceZeroRep center).ρ g y - y) ∈ Z)
    (cocycles : ∀ z ∈ Z, ∀ g t, (traceZeroRep center).ρ g (z t) - z (g * t) + z g = 0)
    (stationary : ∀ σ ∈ family, ∀ g, (lev R) (σ g) = (lev R) (center g))
    (correct : ∀ j ≤ R, ∀ a, bound ≤ a → ∀ fit : j ≤ a,
      bufferedIntegralRealizes433 π family a j fit (reducedLocalMatrixLattice433 π Z j : Set _)) :
    ∃ B : GL I O, (lev N) B = C ∧
      let center' := reframeIntegralLocalRepresentation433 B center
      let family' := reframeIntegralLocalRepresentation433 B '' family
      let Z' := Z.map (reframeIntegralLocalCochains433 B).toLinearMap
      (∀ g, seed (place g) = (lev N) (center' g)) ∧ center' ∈ family' ∧
      Module.finrank O Z' = Module.finrank O Z ∧
      (∀ σ ∈ family', Continuous σ ∧
        GeneralLinearGroup.det.comp σ = GeneralLinearGroup.det.comp center) ∧
      (∀ a : O, a ≠ 0 → ∀ z : H → T, a • z ∈ Z' ↔ z ∈ Z') ∧
      (∀ y, (fun g => (traceZeroRep center').ρ g y - y) ∈ Z') ∧
      (∀ z ∈ Z', ∀ g t, (traceZeroRep center').ρ g (z t) - z (g * t) + z g = 0) ∧
      (∀ σ ∈ family', ∀ g, (lev R) (σ g) = (lev R) (center' g)) ∧
      ∀ j ≤ R, ∀ a, bound ≤ a → ∀ fit : j ≤ a,
        bufferedIntegralRealizes433 π family' a j fit (reducedLocalMatrixLattice433 π Z' j : Set _) := by
  obtain ⟨B, readB⟩ := liftTheFiniteSeedConjugator433 π hπ positive C
  let cochain : (H → T) ≃ₗ[O] (H → T) := reframeIntegralLocalCochains433 B
  have traceRead (z : H → T) (g : H) : cochain z g = traceZeroConjugation B (z g) := rfl
  have determinant (σ : H →* GL I O) :
      GeneralLinearGroup.det.comp (reframeIntegralLocalRepresentation433 B σ) =
        GeneralLinearGroup.det.comp σ := by
    apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (B * σ g * B⁻¹) = GeneralLinearGroup.det (σ g)
    rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det B), mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨B, readB, ?_, ⟨center, inside, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    rw [reframeIntegralLocalMatrixLevel433, readB, conjRead]
  · exact (Submodule.equivMapOfInjective cochain.toLinearMap cochain.injective Z).finrank_eq.symm
  · rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨cσ, dσ⟩ := members σ hσ
    exact ⟨(continuous_const.mul cσ).mul continuous_const, (determinant σ).trans dσ⟩
  · intro a ha z
    change a • z ∈ Z.map cochain.toLinearMap ↔ z ∈ Z.map cochain.toLinearMap
    have insideMap (u : H → T) : u ∈ Z.map cochain.toLinearMap ↔ cochain.symm u ∈ Z := by
      constructor
      · rintro ⟨v, hv, hvu⟩
        rw [← hvu]
        exact (cochain.symm_apply_apply v).symm ▸ hv
      · intro hu
        exact ⟨cochain.symm u, hu, cochain.apply_symm_apply u⟩
    simpa only [insideMap, map_smul] using saturated a ha (cochain.symm z)
  · intro y
    let x := (traceZeroConjugation B).symm y
    have equal : traceZeroConjugation B x = y := AddEquiv.apply_symm_apply _ _
    refine ⟨_, boundaries x, funext fun g => ?_⟩
    change cochain (fun g => (traceZeroRep center).ρ g x - x) g = _
    rw [traceRead, map_sub, ← reframeIntegralLocalAdjoint433, equal]
  · rintro _ ⟨z, hz, rfl⟩ g t
    change (traceZeroRep (reframeIntegralLocalRepresentation433 B center)).ρ g (cochain z t) -
      cochain z (g * t) + cochain z g = 0
    rw [traceRead, traceRead, traceRead, reframeIntegralLocalAdjoint433, ← map_sub, ← map_add,
      cocycles z hz g t, map_zero]
  · rintro _ ⟨σ, hσ, rfl⟩ g
    rw [reframeIntegralLocalMatrixLevel433, reframeIntegralLocalMatrixLevel433, stationary σ hσ g]
  · intro j hj a ha fit
    exact integralLocalFrameChange_preservesEveryBufferedRealization433 π B family Z a j fit
      (correct j hj a ha fit)

#print axioms theSameStationaryLocalPlan_marksTheActualConjugateSeed433

end LiftingAudit
