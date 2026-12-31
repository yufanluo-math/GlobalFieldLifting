module

public import RegularFrobeniusPrescription
public import PrincipalAdicMatrixKernel
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section


/-! The determinant-one multiplier and the tame Frobenius relation of
Lemma 6.5 in the actual integral matrix group. -/
noncomputable section
namespace LiftingAudit
open Matrix
open scoped BigOperators MatrixGroups
set_option Elab.async false
set_option maxHeartbeats 1050000
set_option hygiene false
variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

def markedToralEntry433 (i : I) (s : Oˣ) (x : I) : Oˣ := if x = i then s else 1

def markedToralPair433 (i j : I) (s : Oˣ) : GL I O :=
  RegularFrobenius.diagonalUnit (fun x => markedToralEntry433 i s x * markedToralEntry433 j s⁻¹ x)

def markedToralExceptionalInertia433 (i : I) (ζ : Oˣ) (a : ℕ) : GL I O :=
  RegularFrobenius.diagonalUnit (markedToralEntry433 i (ζ ^ a))

theorem markedToralPair_det433 (i j : I) (s : Oˣ) : (markedToralPair433 i j s).val.det = 1 := by
  change (Matrix.diagonal fun x : I => ((markedToralEntry433 i s x * markedToralEntry433 j s⁻¹ x : Oˣ) : O)).det = 1
  rw [Matrix.det_diagonal]
  have hi : (∏ x : I, markedToralEntry433 i s x) = s := by classical simp [markedToralEntry433]
  have hj : (∏ x : I, markedToralEntry433 j s⁻¹ x) = s⁻¹ := by classical simp [markedToralEntry433]
  have h : (∏ x : I, markedToralEntry433 i s x * markedToralEntry433 j s⁻¹ x) = 1 := by
    rw [Finset.prod_mul_distrib, hi, hj, mul_inv_cancel]
  simpa only [Units.coe_prod, Units.val_one] using congrArg Units.val h

theorem markedToralPair_commutesDiagonal433 (i j : I) (s : Oˣ) (y : I → Oˣ) :
    Commute (markedToralPair433 i j s) (RegularFrobenius.diagonalUnit y) := by
  apply Units.ext
  change (Matrix.diagonal _ * Matrix.diagonal _ : Matrix I I O) = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  apply mul_comm

theorem markedToral_modifyFrobenius433 (i j : I) (s : Oˣ) (y : I → Oˣ)
    (F : GL I O) (Q : ℕ) (hy : F * RegularFrobenius.diagonalUnit y * F⁻¹ = (RegularFrobenius.diagonalUnit y)^Q) :
    let Z := markedToralPair433 i j s
    let Y := RegularFrobenius.diagonalUnit y
    (Z*F).val.det = F.val.det ∧ (Z*F)*Y*(Z*F)⁻¹ = Y^Q := by
  let Z := markedToralPair433 i j s
  let Y := RegularFrobenius.diagonalUnit y
  refine ⟨?_,?_⟩
  · change (Z.val*F.val).det = F.val.det
    rw [Matrix.det_mul, markedToralPair_det433, one_mul]
  · have hc : Commute Z (Y^Q) := (markedToralPair_commutesDiagonal433 i j s y).pow_right Q
    change (Z*F)*Y*(Z*F)⁻¹ = Y^Q
    calc
      (Z*F)*Y*(Z*F)⁻¹ = Z*(F*Y*F⁻¹)*Z⁻¹ := by group
      _ = Z*(Y^Q)*Z⁻¹ := by rw [hy]
      _ = Y^Q := by rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

omit [Fintype I] [DecidableEq I] in
theorem markedToral_actualUnit433 [IsLocalRing O] (π b : O)
    (hπ : π ∈ IsLocalRing.maximalIdeal O) (d : ℕ) : ∃ s : Oˣ, (s : O) = 1 + π^(d+1)*b := by
  let f := IsLocalRing.residue O
  have hp : f π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have hu : IsUnit (1+π^(d+1)*b) := by
    apply isUnit_of_map_unit f
    rw [map_add, map_one, map_mul, map_pow, hp, zero_pow (Nat.succ_ne_zero d), zero_mul, add_zero]
    exact isUnit_one
  exact ⟨hu.unit, hu.unit_spec⟩
#print axioms markedToralPair_det433
#print axioms markedToralPair_commutesDiagonal433
#print axioms markedToral_modifyFrobenius433
#print axioms markedToral_actualUnit433
end LiftingAudit
