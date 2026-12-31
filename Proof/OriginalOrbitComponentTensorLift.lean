module

public import OriginalOrbitComponentInduction
public import ActualSingleOrbitTensorLift

@[expose] public section


noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {R k G V T I J : Type*} [CommRing R] [Field k] [Group G] [MulAction G T]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G]
variable [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (ρbar : G →* (V ≃ₗ[k] V)) (S : T → Submodule k V)
variable (hS : ∀ g t, (S t).map (ρbar g).toLinearMap = S (g • t)) (hD : iSupIndep S) (t : T)

local notation "H" => MulAction.stabilizer G t
local notation "U" => originalOrbitComponent (G := G) S t
local notation "rU" => originalOrbitComponentAction ρbar S hS t

include hD in
/-- The original-group tensor-induced lift on an actual orbit
component. Independence and spanning of the translated blocks follow
from the actual orbit, so they are not separately supplied. -/
theorem lift_original_orbit_component_tensor (red : R →+* k) (θ : kˣ →* Rˣ)
    (hH : IsOpen (H : Set G)) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (P : Subgroup H) [P.Normal]
    (ρ : H →* GL I R) (ρ₀ : H →* GL I k) (cρ : Continuous ρ)
    (hρ : (GeneralLinearGroup.map red).comp ρ = ρ₀)
    (dρ : ∀ g, GeneralLinearGroup.det (ρ g) = θ (GeneralLinearGroup.det (ρ₀ g)))
    (μ : H ⧸ P →* GL J R) (μ₀ : H ⧸ P →* GL J k) (cμ : Continuous μ)
    (hμ : (GeneralLinearGroup.map red).comp μ = μ₀)
    (dμ : ∀ g, GeneralLinearGroup.det (μ g) = θ (GeneralLinearGroup.det (μ₀ g)))
    (E : ((I × J) → k) ≃ₗ[k] S t)
    (hE : ∀ h x, (E (matrixGroupLinearHom (tensorStabilizerBlock ρ₀
      (μ₀.comp (QuotientGroup.mk' P)) h) x)).val = ρbar h.val (E x).val) :
    ∃ (Lift : G →* GL ((I × J) × (G ⧸ H)) R)
      (e : (((I × J) × (G ⧸ H)) → k) ≃ₗ[k] U),
      Continuous Lift ∧
      (∀ g x, (e ((GeneralLinearGroup.map red (Lift g)).val *ᵥ x)).val = ρbar g (e x).val) ∧
      ∀ g, GeneralLinearGroup.det (Lift g) =
        inducedSignCorrection (I := I × J) (actualInductionCosetFrame H) θ g *
          θ (LinearEquiv.det (rU g)) := by
  let ι := originalOrbitComponentBlock (G := G) S t
  let ι' := ι.comp E.toLinearMap
  have hi' : Function.Injective ι' :=
    (originalOrbitComponentBlock_injective (G := G) S t).comp E.injective
  have hinter (h : H) (x : (I × J) → k) :
      ι' (matrixGroupLinearHom (tensorStabilizerBlock ρ₀
        (μ₀.comp (QuotientGroup.mk' P)) h) x) = rU h.val (ι' x) := by
    exact Subtype.ext (hE h x)
  have hEq (j : G ⧸ H) : LinearMap.range (residualOrbitBlock H rU ι' j) =
      LinearMap.range (residualOrbitBlock H rU ι j) := by
    change LinearMap.range ((residualOrbitBlock H rU ι j).comp E.toLinearMap) = _
    exact LinearMap.range_comp_of_range_eq_top _ (f := E.toLinearMap)
      (LinearMap.range_eq_top.mpr E.surjective)
  obtain ⟨hDirect, hSpan⟩ := originalOrbitComponent_blocks_direct ρbar S hS hD t
  have hiDirect : iSupIndep (fun j => LinearMap.range (residualOrbitBlock H rU ι' j)) := by
    simp only [hEq]
    exact hDirect
  have hiSpan : (⨆ j, LinearMap.range (residualOrbitBlock H rU ι' j)) = ⊤ := by
    simp only [hEq]
    exact hSpan
  obtain ⟨Lift, e, cLift, hred, hdet⟩ :=
    lift_original_single_orbit_tensor red θ H hH P ρ ρ₀ cρ hρ dρ μ μ₀ cμ hμ dμ
      rU ι' hi' hinter hiDirect hiSpan
  exact ⟨Lift, e, cLift, fun g x => congrArg Subtype.val (hred g x), hdet⟩

#print axioms lift_original_orbit_component_tensor

end LiftingCharZero.CHT
