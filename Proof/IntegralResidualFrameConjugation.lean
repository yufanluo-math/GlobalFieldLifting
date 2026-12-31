module

public import Mathlib.Topology.Algebra.Group.Matrix
public import ResidualMatrixUnitDeterminantLift

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

open LiftingCharZero.TameJordan Matrix
open scoped MatrixGroups

variable {R k G D : Type*} [CommRing R] [Field k] [Group G]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
variable [Fintype D] [DecidableEq D]

/-- An integral lift whose reduction is intertwined with the original
residual frame can be continuously conjugated to have that exact
residual matrix action, preserving its integral determinant. -/
theorem lift_in_original_residual_frame
    (f : R →+* k) (hf : Function.Surjective f)
    (hu : ∀ x, IsUnit (f x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x)
    (ρ : G →* GL D k) (L : G →* GL D R) (cL : Continuous L) (A : GL D k)
    (hA : ∀ g, ρ g * A = A * GeneralLinearGroup.map f (L g)) :
    ∃ L' : G →* GL D R, Continuous L' ∧
      (GeneralLinearGroup.map f).comp L' = ρ ∧
      ∀ g, GeneralLinearGroup.det (L' g) = GeneralLinearGroup.det (L g) := by
  obtain ⟨B,hB,_⟩ := lift_residual_matrix_with_section_det f hf hu θ hθ A
  let L' := (MulAut.conj B).toMonoidHom.comp L
  refine ⟨L', (continuous_const.mul cL).mul continuous_const, ?_, ?_⟩
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.map f (B * L g * B⁻¹) = ρ g
    rw [map_mul, map_mul, map_inv, hB, ← hA, mul_assoc, mul_inv_cancel, mul_one]
  · intro g
    change GeneralLinearGroup.det (B * L g * B⁻¹) = GeneralLinearGroup.det (L g)
    rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det B) (GeneralLinearGroup.det (L g)),
      mul_assoc, mul_inv_cancel, mul_one]

#print axioms lift_in_original_residual_frame

end LiftingCharZero.CHT
