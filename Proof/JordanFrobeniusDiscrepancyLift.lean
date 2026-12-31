module

public import JordanCentralizerUnitLift
public import JordanFrobeniusPowerCommutant

@[expose] public section


noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped MatrixGroups

variable {R k : Type*} [CommRing R] [Field k]
variable {n : ℕ} (m : Fin n → ℕ)

/-- Entrywise reduction preserves the literal Jordan shift. -/
theorem map_JordanShift (f : R →+* k) :
    f.mapMatrix (shiftMatrix (m := m) 1) = shiftMatrix (m := m) 1 := by
  ext i j
  change f (shiftMatrix (m := m) 1 i j) = shiftMatrix (m := m) 1 i j
  unfold shiftMatrix
  split_ifs <;> simp

/-- The residual Frobenius discrepancy is in the ordinary Jordan
centralizer; correcting it integrally produces a Frobenius matrix with
the original reduction and exact determinant. The arithmetic block
substitution supplies the normalizer `S`, whose determinant is assumed
to agree with the multiplicative section of its reduction. -/
theorem lift_JordanFrobenius_discrepancy (f : R →+* k) (hf : Function.Surjective f)
    (hu : ∀ x, IsUnit (f x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x)
    (Q d : ℕ) (hQ : IsUnit (Q : k))
    (hnil : (shiftMatrix (R := k) (m := m) 1) ^ d = 0)
    (S : GL (Index m) R)
    (hS : S.val * (1 + shiftMatrix (m := m) 1) =
      (1 + shiftMatrix (m := m) 1) ^ Q * S.val)
    (hdetS : θ (GeneralLinearGroup.det (GeneralLinearGroup.map f S)) = GeneralLinearGroup.det S)
    (X₀ : GL (Index m) k)
    (hX₀ : X₀.val * (1 + shiftMatrix (m := m) 1) =
      (1 + shiftMatrix (m := m) 1) ^ Q * X₀.val) :
    ∃ X : GL (Index m) R, GeneralLinearGroup.map f X = X₀ ∧
      X.val * (1 + shiftMatrix (m := m) 1) =
        (1 + shiftMatrix (m := m) 1) ^ Q * X.val ∧
      GeneralLinearGroup.det X = θ (GeneralLinearGroup.det X₀) := by
  let U : Matrix (Index m) (Index m) R := 1 + shiftMatrix (m := m) 1
  let U₀ : Matrix (Index m) (Index m) k := 1 + shiftMatrix (m := m) 1
  let T := GeneralLinearGroup.map f S
  have hUred : f.mapMatrix U = U₀ := by
    change f.mapMatrix (1 + shiftMatrix (m := m) 1) = 1 + shiftMatrix (m := m) 1
    rw [map_add, map_one, map_JordanShift m f]
  have hT : T.val * U₀ = U₀ ^ Q * T.val := by
    have h := congrArg (f.mapMatrix : Matrix (Index m) (Index m) R →+* _) hS
    change f.mapMatrix (S.val * U) = f.mapMatrix (U ^ Q * S.val) at h
    change f.mapMatrix S.val * U₀ = U₀ ^ Q * f.mapMatrix S.val
    simpa only [map_mul, map_pow, hUred] using h
  have hTvalinv : T.val * (T⁻¹).val = 1 := T.val_inv
  have hTinvval : (T⁻¹).val * T.val = 1 := T.inv_val
  have hTinv : (T⁻¹).val * U₀ ^ Q = U₀ * (T⁻¹).val := by
    calc
      (T⁻¹).val * U₀ ^ Q = (T⁻¹).val * ((U₀ ^ Q * T.val) * (T⁻¹).val) := by
        rw [mul_assoc (U₀ ^ Q), hTvalinv, mul_one]
      _ = (T⁻¹).val * ((T.val * U₀) * (T⁻¹).val) := by rw [hT]
      _ = ((T⁻¹).val * T.val) * U₀ * (T⁻¹).val := by simp only [mul_assoc]
      _ = U₀ * (T⁻¹).val := by rw [hTinvval, one_mul]
  let C₀ := X₀ * T⁻¹
  have hC₀pow : Commute C₀.val (U₀ ^ Q) := by
    change (X₀.val * (T⁻¹).val) * U₀ ^ Q = U₀ ^ Q * (X₀.val * (T⁻¹).val)
    rw [mul_assoc, hTinv, ← mul_assoc, hX₀, mul_assoc]
  have hC₀ : Commute C₀.val (shiftMatrix (m := m) 1) :=
    (commutes_unipotentJordan_iff C₀.val).1
      ((commute_unipotent_pow_iff k (shiftMatrix (m := m) 1) C₀.val d Q hnil hQ).1 hC₀pow)
  obtain ⟨C, hCred, hC, hCdet⟩ := lift_JordanCentralizer_unit m f hf hu θ hθ C₀ hC₀
  have hCU : Commute C.val (U ^ Q) := ((commutes_unipotentJordan_iff C.val).2 hC).pow_right Q
  have hCX : C₀ * T = X₀ := by simp [C₀, mul_assoc]
  refine ⟨C * S, ?_, ?_, ?_⟩
  · rw [map_mul, hCred]
    exact hCX
  · change (C.val * S.val) * U = U ^ Q * (C.val * S.val)
    rw [mul_assoc, hS, ← mul_assoc, hCU.eq, mul_assoc]
  · rw [map_mul, hCdet, ← hdetS, ← map_mul θ, ← map_mul (GeneralLinearGroup.det), hCX]

#print axioms map_JordanShift
#print axioms lift_JordanFrobenius_discrepancy

end LiftingCharZero.TameJordan
