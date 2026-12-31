module

public import TensorStabilizerBlock
public import IntegralCosetInductionContinuity
public import InducedDeterminantTransfer

@[expose] public section


noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {R k G I J : Type*} [CommRing R] [CommRing k] [Group G]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Assemble a lifted constituent and a lifted multiplicity module of
arbitrary finite dimension on the literal stabilizer quotient, and
induce to the original group. Both coefficient reduction and the exact
quadratic determinant correction are computed on the actual coset
frame. -/
theorem induce_tensor_multiplicity_lift (red : R →+* k) (θ : kˣ →* Rˣ)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (P : Subgroup H) [P.Normal]
    (ρ : H →* GL I R) (ρ₀ : H →* GL I k) (cρ : Continuous ρ)
    (hρ : (GeneralLinearGroup.map red).comp ρ = ρ₀)
    (dρ : ∀ g, GeneralLinearGroup.det (ρ g) = θ (GeneralLinearGroup.det (ρ₀ g)))
    (μ : H ⧸ P →* GL J R) (μ₀ : H ⧸ P →* GL J k) (cμ : Continuous μ)
    (hμ : (GeneralLinearGroup.map red).comp μ = μ₀)
    (dμ : ∀ g, GeneralLinearGroup.det (μ g) = θ (GeneralLinearGroup.det (μ₀ g))) :
    let q := QuotientGroup.mk' P
    let frame := actualInductionCosetFrame H
    let σ₀ := tensorStabilizerBlock ρ₀ (μ₀.comp q)
    let σ := tensorStabilizerBlock ρ (μ.comp q)
    Continuous σ ∧ (GeneralLinearGroup.map red).comp σ = σ₀ ∧
      Continuous (induceMatrixInCosetFrame frame σ) ∧
      (GeneralLinearGroup.map red).comp (induceMatrixInCosetFrame frame σ) =
        induceMatrixInCosetFrame frame σ₀ ∧
      ∀ g, GeneralLinearGroup.det (induceMatrixInCosetFrame frame σ g) =
        inducedSignCorrection (I := I × J) frame θ g *
          θ (GeneralLinearGroup.det (induceMatrixInCosetFrame frame σ₀ g)) := by
  let q := QuotientGroup.mk' P
  let frame := actualInductionCosetFrame H
  let σ₀ := tensorStabilizerBlock ρ₀ (μ₀.comp q)
  let σ := tensorStabilizerBlock ρ (μ.comp q)
  have cσ : Continuous σ := continuous_tensorStabilizerBlock ρ (μ.comp q) cρ
    (cμ.comp QuotientGroup.continuous_mk)
  have hσ : (GeneralLinearGroup.map red).comp σ = σ₀ := by
    rw [tensorStabilizerBlock_map, hρ, ← MonoidHom.comp_assoc, hμ]
  have dσ (g : H) : GeneralLinearGroup.det (σ g) = θ (GeneralLinearGroup.det (σ₀ g)) := by
    change GeneralLinearGroup.det (tensorStabilizerBlock ρ (μ.comp q) g) = _
    rw [tensorStabilizerBlock_det, show σ₀ = tensorStabilizerBlock ρ₀ (μ₀.comp q) from rfl,
      tensorStabilizerBlock_det, map_mul, map_pow, map_pow, dρ]
    exact congrArg (fun u : Rˣ => θ (GeneralLinearGroup.det (ρ₀ g)) ^ Fintype.card J * u ^ Fintype.card I)
      (dμ (q g))
  refine ⟨cσ, hσ, induceActualCosetMatrix_continuous H hH σ cσ, ?_, ?_⟩
  · rw [induceMatrixInCosetFrame_map, hσ]
  · exact induceMatrix_det_transfer frame θ σ σ₀ dσ

#print axioms induce_tensor_multiplicity_lift

end LiftingCharZero.CHT
