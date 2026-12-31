module

public import FiniteCosetInduction
public import InducedBlockDeterminant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


noncomputable section
set_option maxHeartbeats 3500000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups BigOperators

variable {R G I J : Type*} [CommRing R] [Group G]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {H : Subgroup G} (frame : InductionCosetFrame H J)

def matrixGroupLinearHom : GL I R →* ((I → R) ≃ₗ[R] (I → R)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R (I → R)).toMonoidHom.comp
    Matrix.GeneralLinearGroup.toLin.toMonoidHom

def inductionFlatten : (J → I → R) ≃ₗ[R] ((I × J) → R) where
  toFun x p := x p.2 p.1
  invFun x j i := x (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual integral finite-coset induction, in the product basis indexed
by a block coordinate and a literal coset. -/
def induceMatrixInCosetFrame (ρ : H →* GL I R) : G →* GL (I × J) R :=
  (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (inductionFlatten (I := I) (J := J) (R := R)).conjRingEquiv.toMonoidHom |>.comp
      (induceInCosetFrame frame (matrixGroupLinearHom.comp ρ))).toHomUnits

/-- Matrix multiplication on the product basis is the original induced
linear action on the same actual coset coordinates. -/
theorem induceMatrixInCosetFrame_mulVec (ρ : H →* GL I R) (g : G) (x : J → I → R) :
    (induceMatrixInCosetFrame frame ρ g).val *ᵥ inductionFlatten x =
      inductionFlatten (induceInCosetFrame frame (matrixGroupLinearHom.comp ρ) g x) := by
  rw [← Matrix.toLinAlgEquiv'_apply]
  change Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' _) (inductionFlatten x) = _
  rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']
  rfl

/-- The integral induced matrix is the actual block matrix with the
row permutation inverse to the original coset action. -/
theorem induceMatrixInCosetFrame_val (ρ : H →* GL I R) (g : G) :
    (induceMatrixInCosetFrame frame ρ g).val =
      permutedBlockMatrix (frame.perm g).symm
        (fun j => (ρ (inductionCosetBlock frame g j)).val) := by
  classical
  ext a b
  rcases a with ⟨i, j⟩
  rcases b with ⟨m, l⟩
  let j' := (frame.perm g).symm j
  let A := ρ (inductionCosetBlock frame g j')
  let v : I → R := fun b => (Pi.single (m, l) (1 : R) : (I × J) → R) (b, j')
  change (LinearMap.toMatrixAlgEquiv' _) (i, j) (m, l) = _
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  change (A.val *ᵥ v) i = _
  rw [permutedBlockMatrix, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  change (A.val *ᵥ v) i = if j' = l then _ else 0
  by_cases h : j' = l
  · rw [if_pos h]
    have hv : v = Pi.single m 1 := by
      funext b
      by_cases hb : b = m
      · subst b
        simp [v, h]
      · have hpair : (b, j') ≠ (m, l) := fun he => hb (congrArg Prod.fst he)
        simp only [v, Pi.single_eq_of_ne hpair, Pi.single_eq_of_ne hb]
    rw [hv, Matrix.mulVec_single_one]
    rfl
  · rw [if_neg h]
    have hv : v = 0 := by
      funext b
      have hpair : (b, j') ≠ (m, l) := fun he => h (congrArg Prod.snd he)
      simp only [v, Pi.single_eq_of_ne hpair, Pi.zero_apply]
    rw [hv, Matrix.mulVec_zero]
    exact rfl

/-- Scalar reduction commutes with actual integral induction in the
identical coset and product basis. -/
theorem induceMatrixInCosetFrame_map {S : Type*} [CommRing S] (f : R →+* S)
    (ρ : H →* GL I R) :
    (Matrix.GeneralLinearGroup.map f).comp (induceMatrixInCosetFrame frame ρ) =
      induceMatrixInCosetFrame frame ((Matrix.GeneralLinearGroup.map f).comp ρ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  change f.mapMatrix (induceMatrixInCosetFrame frame ρ g).val = _
  rw [induceMatrixInCosetFrame_val, induceMatrixInCosetFrame_val]
  ext a b
  simp only [permutedBlockMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.submatrix_apply, Matrix.blockDiagonal_apply, MonoidHom.comp_apply]
  split_ifs
  · rfl
  · simp only [map_zero]

/-- The determinant of actual integral induction is the product of the
original stabilizer block determinants times its fixed quadratic
permutation character. -/
theorem induceMatrixInCosetFrame_det (ρ : H →* GL I R) (g : G) :
    ((Matrix.GeneralLinearGroup.det (induceMatrixInCosetFrame frame ρ g) : Rˣ) : R) =
      ((((inducedBlockSign (I := I) frame.perm g : ℤˣ) : ℤ) : R)) *
        ∏ j, ((Matrix.GeneralLinearGroup.det (ρ (inductionCosetBlock frame g j)) : Rˣ) : R) := by
  change (induceMatrixInCosetFrame frame ρ g).val.det = _
  rw [induceMatrixInCosetFrame_val, det_permutedBlockMatrix]
  have hs : Equiv.Perm.sign ((Equiv.refl I).prodCongr (frame.perm g).symm) =
      inducedBlockSign (I := I) frame.perm g := by
    change Equiv.Perm.sign (((Equiv.refl I).prodCongr (frame.perm g)).symm) = _
    rw [Equiv.Perm.sign_symm]
    rfl
  rw [hs]
  rfl

#print axioms induceMatrixInCosetFrame_mulVec
#print axioms induceMatrixInCosetFrame_val
#print axioms induceMatrixInCosetFrame_map
#print axioms induceMatrixInCosetFrame_det

end LiftingCharZero.CHT
