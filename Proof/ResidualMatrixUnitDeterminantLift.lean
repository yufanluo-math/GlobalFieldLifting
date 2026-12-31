module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


noncomputable section
set_option maxHeartbeats 2700000

namespace LiftingCharZero.TameJordan

open Matrix
open scoped MatrixGroups

variable {R k I : Type*} [CommRing R] [CommRing k] [Fintype I] [DecidableEq I]

/-- Lift a unit matrix along a surjective unit-reflecting coefficient
map with a multiplicative section on units, preserving precisely the
section of the original unit determinant. This includes dimension zero. -/
theorem lift_residual_matrix_with_section_det (f : R →+* k) (hf : Function.Surjective f)
    (hu : ∀ x, IsUnit (f x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x) (A : GL I k) :
    ∃ B : GL I R, Matrix.GeneralLinearGroup.map f B = A ∧
      Matrix.GeneralLinearGroup.det B = θ (Matrix.GeneralLinearGroup.det A) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    let : IsEmpty I := h
    have hA : A = 1 := by apply Units.ext; ext i j; exact isEmptyElim i
    subst A
    exact ⟨1, map_one _, by simp⟩
  | inr h =>
    let i : I := Classical.choice h
    let B : Matrix I I R := fun j l => (hf (A.val j l)).choose
    have hB : B.map f = A.val := by
      ext j l
      exact (hf (A.val j l)).choose_spec
    have hdetB : f B.det = (Matrix.GeneralLinearGroup.det A).val := by
      rw [RingHom.map_det]
      exact congrArg Matrix.det hB
    have huB : IsUnit B.det := hu _ (by rw [hdetB]; exact (Matrix.GeneralLinearGroup.det A).isUnit)
    let w := huB.unit
    have hw : w.val = B.det := huB.unit_spec
    let δ := θ (Matrix.GeneralLinearGroup.det A)
    let u := δ * w⁻¹
    have hred_u : f u.val = 1 := by
      have hW : Units.map f.toMonoidHom w = Matrix.GeneralLinearGroup.det A := by
        apply Units.ext
        change f w.val = _
        rw [hw, hdetB]
      have hu' : Units.map f.toMonoidHom u = 1 := by
        change Units.map f.toMonoidHom (δ * w⁻¹) = 1
        rw [map_mul, map_inv, hW, show Units.map f.toMonoidHom δ = _ from hθ _, mul_inv_cancel]
      exact congrArg Units.val hu'
    let C := B.updateRow i (u.val • B i)
    have hdetC : C.det = δ.val := by
      rw [show C = B.updateRow i (u.val • B i) from rfl,
        Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, ← hw]
      change ((δ * w⁻¹) * w).val = δ.val
      rw [inv_mul_cancel_right]
    have hC : C.map f = A.val := by
      rw [← hB]
      ext j l
      by_cases hj : j = i
      · subst j
        change f ((B.updateRow i (u.val • B i)) i l) = f (B i l)
        rw [Matrix.updateRow_self]
        change f (u.val * B i l) = f (B i l)
        rw [map_mul, hred_u, one_mul]
      · change f ((B.updateRow i (u.val • B i)) j l) = f (B j l)
        rw [Matrix.updateRow_ne hj]
    let Cunit := Matrix.GeneralLinearGroup.mk'' C (by rw [hdetC]; exact δ.isUnit)
    exact ⟨Cunit, Units.ext hC, Units.ext hdetC⟩

#print axioms lift_residual_matrix_with_section_det

end LiftingCharZero.TameJordan
