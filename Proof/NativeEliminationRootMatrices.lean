module

public import IntegralWindowAlgebra
public import RegularFrobeniusPrescription
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section


noncomputable section

open scoped BigOperators MatrixGroups

namespace LiftingAudit.NativeEliminationWindow

open Matrix RegularFrobenius IntegralWindowAlgebra

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

/-- The literal integral root matrix for the chosen ordered pair. -/
abbrev rootMatrix (i j : I) : Matrix I I O := Matrix.single i j 1

/-- The actual root unipotent in the matrix unit group. -/
def rootUnit (i j : I) (h : i ≠ j) (a : O) : GL I O :=
  GeneralLinearGroup.mk'' (Matrix.transvection i j a) (by rw [Matrix.det_transvection_of_ne _ _ h]; exact isUnit_one)

theorem rootUnit_val (i j : I) (h : i ≠ j) (a : O) :
    (rootUnit i j h a).val = 1 + a • rootMatrix i j := by
  change 1 + Matrix.single i j a = 1 + a • Matrix.single i j 1
  congr 1
  ext d e
  simp [Matrix.single, Matrix.smul_apply]

theorem det_rootUnit (i j : I) (h : i ≠ j) (a : O) :
    GeneralLinearGroup.det (rootUnit i j h a) = 1 :=
  Units.ext (Matrix.det_transvection_of_ne _ _ h _)

theorem rootUnit_mul (i j : I) (h : i ≠ j) (a b : O) :
    rootUnit i j h a * rootUnit i j h b = rootUnit i j h (a+b) :=
  Units.ext (Matrix.transvection_mul_transvection_same _ _ h a b)

theorem rootUnit_pow (i j : I) (h : i ≠ j) (a : O) (Q : ℕ) :
    rootUnit i j h a ^ Q = rootUnit i j h ((Q : O)*a) := by
  induction Q with
  | zero =>
    apply Units.ext
    rw [rootUnit_val]
    simp
  | succ Q hQ =>
    rw [pow_succ, hQ, rootUnit_mul, Nat.cast_succ, add_mul, one_mul]

/-- The actual diagonal and root unipotent obey the tame relation exactly. -/
theorem diagonal_root_relation (i j : I) (h : i ≠ j) (t : I → Oˣ) (a : O) (Q : ℕ)
    (ratio : (t i : O) = (Q : O) * (t j : O)) :
    diagonalUnit t * rootUnit i j h a * (diagonalUnit t)⁻¹ = (rootUnit i j h a)^Q := by
  rw [rootUnit_pow, mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change diagonal (fun i => (t i : O)) * (rootUnit i j h a).val =
    (rootUnit i j h ((Q : O)*a)).val * diagonal (fun i => (t i : O))
  rw [rootUnit_val, rootUnit_val, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul]
  congr 1
  rw [diagonal_mul_root i j (fun k : I => (t k : O)) (Q : O) ratio, ← smul_mul_assoc,
    smul_smul, mul_comm a (Q : O)]

/-- The direction in the Frobenius coordinate can be solved integrally
using the unit slope of each actual off-diagonal adjoint gap. -/
theorem exists_divided_frobenius_direction (π : O) (s : ℕ) (t : I → Oˣ) (u : I → I → Oˣ)
    (gap : ∀ i j, i ≠ j → (t i : O) - (t j : O) = π^s * (u i j : O) * (t j : O))
    (Z : Matrix I I O) (hZ : ∀ i, Z i i = 0) :
    ∃ B : Matrix I I O,
      (diagonalUnit t).val * B - B * (diagonalUnit t).val =
        π^s • (Z * (diagonalUnit t).val) := by
  let B : Matrix I I O := fun i j => Z i j * ((u i j)⁻¹ : Oˣ)
  refine ⟨B, ?_⟩
  ext i j
  change ((diagonal fun i => (t i : O)) * B - B * diagonal fun i => (t i : O)) i j =
    (π^s • (Z * diagonal fun i => (t i : O))) i j
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, mul_diagonal]
  change (t i : O) * B i j - B i j * (t j : O) = π^s * (Z i j * (t j : O))
  by_cases hij : i = j
  · subst j
    simp [B,hZ]
  · calc
      _ = ((t i : O) - (t j : O)) * B i j := by ring
      _ = (π^s * (u i j : O) * (t j : O)) * (Z i j * ↑((u i j)⁻¹ : Oˣ)) := by rw [gap i j hij]
      _ = (π^s * (Z i j * (t j : O))) * ((u i j : O) * ↑((u i j)⁻¹ : Oˣ)) := by ring
      _ = _ := by rw [Units.mul_inv, mul_one]

/-- At depth 3s the divided inertia conjugation still vanishes at
every width r no greater than s. -/
theorem deep_inertia_divided_direction (π : O) (s r : ℕ) (hrs : r ≤ s) (i j : I)
    (h : i ≠ j) (η : O) (B : Matrix I I O) :
    let Y := rootUnit i j h (π^(3*s)*η)
    ∃ ZY : Matrix I I O,
      Y.val*B-B*Y.val = π^s • (ZY*Y.val) ∧ matRed π r ZY = 0 := by
  intro Y
  let N : Matrix I I O := rootMatrix i j
  let ZY := (π^(2*s)*η) • ((N*B-B*N)*(Y⁻¹).val)
  refine ⟨ZY, ?_, ?_⟩
  · have hInv : (Y⁻¹).val * Y.val = 1 := Units.inv_mul Y
    calc
      _ = (π^(3*s)*η) • (N*B-B*N) := by
        change (rootUnit i j h (π^(3*s)*η)).val*B-B*(rootUnit i j h (π^(3*s)*η)).val = _
        rw [rootUnit_val, add_mul, mul_add, one_mul, mul_one,
          smul_mul_assoc, Matrix.mul_smul, smul_sub]
        abel
      _ = _ := by
        rw [show (3*s) = s + 2*s by omega, pow_add, mul_assoc]
        simp only [ZY, smul_mul_assoc, mul_assoc, hInv, mul_one, smul_smul]
  · rw [show ZY = (π^(2*s)*η) • ((N*B-B*N)*(Y⁻¹).val) from rfl,
      mapMatrix_scalar, map_mul, red_power_zero π (by omega : r ≤ 2*s), zero_mul, zero_smul]

#print axioms diagonal_root_relation
#print axioms exists_divided_frobenius_direction
#print axioms deep_inertia_divided_direction

end LiftingAudit.NativeEliminationWindow
