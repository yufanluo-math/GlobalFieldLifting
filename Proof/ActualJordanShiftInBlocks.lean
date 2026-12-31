module

public import NormalizedJordanBlockFamily
public import JordanCommutantCoordinates

@[expose] public section


noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped MatrixGroups BigOperators

variable (R : Type*) [CommRing R] [Nontrivial R]
variable {n : ℕ} (m : Fin n → ℕ)

abbrev RepeatedJordanBlocks := Σ j : Fin n, Fin (m j)

abbrev repeatedJordanLength (b : RepeatedJordanBlocks m) : ℕ := b.1.val + 1

/-- The exact change from `(length, exponent, copy)` to `(length, copy,
exponent)`, preserving the original order of powers within each block. -/
def jordanMonomialReindex : JordanMonomials (repeatedJordanLength m) ≃ Index m where
  toFun := fun ⟨⟨j,u⟩,a⟩ => ⟨⟨j,a⟩,u⟩
  invFun := fun ⟨⟨j,a⟩,u⟩ => ⟨⟨j,u⟩,a⟩
  left_inv := fun ⟨⟨_,_⟩,_⟩ => rfl
  right_inv := fun ⟨⟨_,_⟩,_⟩ => rfl

private def repeatedRootBlocks (b : RepeatedJordanBlocks m) :
    Matrix (Fin (repeatedJordanLength m b)) (Fin (repeatedJordanLength m b)) R :=
  Algebra.leftMulMatrix (truncatedMonomialBasis R (repeatedJordanLength m b))
    (truncatedRoot R (repeatedJordanLength m b))

/-- Multiplication by the collection of truncated variables is exactly
the original centralizer module’s Jordan shift after the literal
basis reindexing. -/
theorem repeatedRootBlocks_reindex :
    reindex (jordanMonomialReindex m) (jordanMonomialReindex m)
      (Matrix.blockDiagonal' (repeatedRootBlocks R m)) = shiftMatrix (m := m) 1 := by
  classical
  ext x y
  rcases x with ⟨⟨j,a⟩,u⟩
  rcases y with ⟨⟨l,b⟩,v⟩
  change Matrix.blockDiagonal' (repeatedRootBlocks R m) ⟨⟨j,u⟩,a⟩ ⟨⟨l,v⟩,b⟩ = _
  have hl (h : b.val + 1 < l.val + 1) :
      shiftMatrix (R := R) (m := m) 1 ⟨⟨j,a⟩,u⟩ ⟨⟨l,b⟩,v⟩ =
        if (⟨⟨l,⟨b.val + 1, h⟩⟩,v⟩ : Index m) = ⟨⟨j,a⟩,u⟩ then 1 else 0 := by
    unfold shiftMatrix
    change (if (if h' : b.val + 1 < l.val + 1 then
       some (⟨⟨l,⟨b.val + 1,h'⟩⟩,v⟩ : Index m) else none) = some ⟨⟨j,a⟩,u⟩ then 1 else 0) = _
    simp only [dif_pos h, Option.some.injEq]
  have hlast (h : ¬ b.val + 1 < l.val + 1) :
      shiftMatrix (R := R) (m := m) 1 ⟨⟨j,a⟩,u⟩ ⟨⟨l,b⟩,v⟩ = 0 := by
    unfold shiftMatrix
    change (if (if h' : b.val + 1 < l.val + 1 then
       some (⟨⟨l,⟨b.val + 1,h'⟩⟩,v⟩ : Index m) else none) = some ⟨⟨j,a⟩,u⟩ then 1 else 0) = _
    simp [h]
  by_cases hjl : (⟨j,u⟩ : RepeatedJordanBlocks m) = ⟨l,v⟩
  · have h : j = l := congrArg Sigma.fst hjl
    subst l
    have h' : u = v := by simpa using hjl
    subst v
    rw [Matrix.blockDiagonal'_apply_eq, repeatedRootBlocks, truncatedRootMatrix_apply]
    by_cases hh : b.val + 1 < j.val + 1
    · rw [hl hh]
      congr 1
      apply propext
      constructor
      · intro ha
        have hfin : (⟨b.val + 1, hh⟩ : Fin (j.val + 1)) = a := Fin.ext ha.symm
        rw [hfin]
      · intro ha
        exact (congrArg (fun x : Index m => x.1.2.val) ha).symm
    · rw [hlast hh, if_neg]
      intro he
      exact hh (he ▸ a.isLt)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hjl]
    by_cases hh : b.val + 1 < l.val + 1
    · rw [hl hh, if_neg]
      intro he
      exact hjl (congrArg (fun x : Index m => (⟨x.1.1,x.2⟩ : RepeatedJordanBlocks m)) he).symm
    · rw [hlast hh]

/-- The literal `1+N` Jordan matrix from the centralizer calculation is
exactly the direct sum of the actual unipotent multiplications in the
reindexed monomial bases. -/
theorem unipotentJordanBlockFamily_reindex :
    Matrix.reindex (jordanMonomialReindex m) (jordanMonomialReindex m)
      (unipotentJordanBlockFamily R (repeatedJordanLength m)) = 1 + shiftMatrix (m := m) 1 := by
  let E := Matrix.reindexAlgEquiv R R (jordanMonomialReindex m)
  let B := Matrix.blockDiagonal'RingHom (fun b : RepeatedJordanBlocks m => Fin (repeatedJordanLength m b)) R
  have hU : (fun b => truncatedUnipotentMatrix R (repeatedJordanLength m b)) =
      1 + repeatedRootBlocks R m := by
    funext b
    unfold truncatedUnipotentMatrix repeatedRootBlocks
    rw [map_add, map_one]
    rfl
  change E (B (fun b => truncatedUnipotentMatrix R (repeatedJordanLength m b))) = _
  rw [hU, map_add, map_one, map_add, map_one]
  exact congrArg ((1 : Matrix (Index m) (Index m) R) + ·) (repeatedRootBlocks_reindex R m)

/-- With all lengths at most `n`, the literal shift is nilpotent with
the uniform exponent `n`. -/
theorem repeatedJordanShift_pow : (shiftMatrix (R := R) (m := m) 1) ^ n = 0 := by
  let E := Matrix.reindexAlgEquiv R R (jordanMonomialReindex m)
  let B := Matrix.blockDiagonal'RingHom (fun b : RepeatedJordanBlocks m => Fin (repeatedJordanLength m b)) R
  rw [← repeatedRootBlocks_reindex R m]
  change (E (B (repeatedRootBlocks R m))) ^ n = 0
  rw [← map_pow, ← map_pow]
  have hN : (repeatedRootBlocks R m) ^ n = 0 := by
    funext b
    let L := Algebra.leftMulMatrix (truncatedMonomialBasis R (repeatedJordanLength m b))
    change (L (truncatedRoot R (repeatedJordanLength m b))) ^ n = 0
    have hl : repeatedJordanLength m b ≤ n := Nat.succ_le_of_lt b.1.isLt
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hl
    have hroot : (truncatedRoot R (repeatedJordanLength m b)) ^ n = 0 := by
      refine (congrArg (fun a : ℕ => (truncatedRoot R (repeatedJordanLength m b)) ^ a) hr).trans ?_
      rw [pow_add, truncatedRoot_pow, zero_mul]
    rw [← map_pow, hroot, map_zero]
  rw [hN, map_zero, map_zero]

#print axioms repeatedRootBlocks_reindex
#print axioms unipotentJordanBlockFamily_reindex
#print axioms repeatedJordanShift_pow

end LiftingCharZero.TameJordan
