module

public import ResidualOrbitInduction
public import InducedTensorMultiplicity
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 650000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {R k G V I J : Type*} [CommRing R] [Field k] [Group G]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G]
variable [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem det_matrixGroupLinearHom_tensor {L : Type*} [Fintype L] [DecidableEq L] (A : GL L k) :
    LinearEquiv.det (matrixGroupLinearHom A) = GeneralLinearGroup.det A := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det (A.val.mulVecLin) = A.val.det
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin']

/-- The lifted constituent and arbitrary-rank tame multiplicity on the
literal stabilizer quotient give the original-group representation of
an entire actual isotypic orbit. The equivariant reduction and
determinant are verified against the original residual representation. -/
theorem lift_original_single_orbit_tensor (red : R →+* k) (θ : kˣ →* Rˣ)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (P : Subgroup H) [P.Normal]
    (ρ : H →* GL I R) (ρ₀ : H →* GL I k) (cρ : Continuous ρ)
    (hρ : (GeneralLinearGroup.map red).comp ρ = ρ₀)
    (dρ : ∀ g, GeneralLinearGroup.det (ρ g) = θ (GeneralLinearGroup.det (ρ₀ g)))
    (μ : H ⧸ P →* GL J R) (μ₀ : H ⧸ P →* GL J k) (cμ : Continuous μ)
    (hμ : (GeneralLinearGroup.map red).comp μ = μ₀)
    (dμ : ∀ g, GeneralLinearGroup.det (μ g) = θ (GeneralLinearGroup.det (μ₀ g)))
    (ρbar : G →* (V ≃ₗ[k] V)) (ι : ((I × J) → k) →ₗ[k] V) (hι : Function.Injective ι)
    (hinter : ∀ h x, ι (matrixGroupLinearHom (tensorStabilizerBlock ρ₀
      (μ₀.comp (QuotientGroup.mk' P)) h) x) = ρbar h.1 (ι x))
    (hDirect : iSupIndep (fun j => LinearMap.range (residualOrbitBlock H ρbar ι j)))
    (hSpan : (⨆ j, LinearMap.range (residualOrbitBlock H ρbar ι j)) = ⊤) :
    ∃ (Lift : G →* GL ((I × J) × (G ⧸ H)) R)
      (e : (((I × J) × (G ⧸ H)) → k) ≃ₗ[k] V),
      Continuous Lift ∧
      (∀ g x, e ((GeneralLinearGroup.map red (Lift g)).val *ᵥ x) = ρbar g (e x)) ∧
      ∀ g, GeneralLinearGroup.det (Lift g) =
        inducedSignCorrection (I := I × J) (actualInductionCosetFrame H) θ g * θ (LinearEquiv.det (ρbar g)) := by
  let frame := actualInductionCosetFrame H
  let σ₀ := tensorStabilizerBlock ρ₀ (μ₀.comp (QuotientGroup.mk' P))
  let σ := tensorStabilizerBlock ρ (μ.comp (QuotientGroup.mk' P))
  let r₀ := matrixGroupLinearHom.comp σ₀
  obtain ⟨_, _, cLift, hred, hdet⟩ := induce_tensor_multiplicity_lift red θ H hH P ρ ρ₀ cρ hρ dρ μ μ₀ cμ hμ dμ
  let Lift := induceMatrixInCosetFrame frame σ
  let A₀ := induceMatrixInCosetFrame frame σ₀
  let b := LinearEquiv.ofBijective (residualOrbitEvaluation H ρbar ι)
    (residualOrbitEvaluation_bijective H ρbar ι hι hDirect hSpan)
  let u := inductionFlatten (I := I × J) (J := G ⧸ H) (R := k)
  let e := u.symm.trans b
  have hEq (g : G) (x : ((I × J) × (G ⧸ H)) → k) : e ((A₀ g).val *ᵥ x) = ρbar g (e x) := by
    obtain ⟨y,rfl⟩ := u.surjective x
    rw [induceMatrixInCosetFrame_mulVec]
    change b (u.symm (u (induceInCosetFrame frame r₀ g y))) = ρbar g (b (u.symm (u y)))
    rw [u.symm_apply_apply, u.symm_apply_apply]
    exact residualOrbitEvaluation_equivariant H ρbar r₀ ι hinter g y
  have dEq (g : G) : GeneralLinearGroup.det (A₀ g) = LinearEquiv.det (ρbar g) := by
    rw [← det_matrixGroupLinearHom_tensor (A₀ g), ← LinearEquiv.det_conj (matrixGroupLinearHom (A₀ g)) e]
    congr 1
    apply LinearEquiv.ext
    intro x
    change e ((A₀ g).val *ᵥ e.symm x) = ρbar g x
    rw [hEq, e.apply_symm_apply]
  refine ⟨Lift, e, cLift, ?_, fun g => ?_⟩
  · intro g x
    have he := DFunLike.congr_fun hred g
    change GeneralLinearGroup.map red (Lift g) = A₀ g at he
    rw [he]
    exact hEq g x
  · exact (hdet g).trans (congrArg (fun d => inducedSignCorrection (I := I × J) frame θ g * θ d) (dEq g))

#print axioms lift_original_single_orbit_tensor

end LiftingCharZero.CHT
