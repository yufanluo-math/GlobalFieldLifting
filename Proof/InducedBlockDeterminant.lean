module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Ring.Int.Units

@[expose] public section


noncomputable section

open scoped BigOperators

namespace LiftingCharZero.CHT

open Matrix

variable {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]

/-- The indexed matrix obtained by permuting the summands of a
block-diagonal matrix, in the induction frame. -/
def permutedBlockMatrix (σ : Equiv.Perm J) (D : J → Matrix I I R) : Matrix (I × J) (I × J) R :=
  (Matrix.blockDiagonal D).submatrix ((Equiv.refl I).prodCongr σ) id

/-- The determinant is the product of the block determinants times
the actual permutation sign. -/
theorem det_permutedBlockMatrix (σ : Equiv.Perm J) (D : J → Matrix I I R) :
    (permutedBlockMatrix σ D).det =
      (((Equiv.Perm.sign ((Equiv.refl I).prodCongr σ) : ℤˣ) : ℤ) : R) * ∏ j, (D j).det := by
  rw [permutedBlockMatrix, Matrix.det_permute, Matrix.det_blockDiagonal]

/-- Taking the determinant of a permuted block matrix preserves the
given multiplicative scalar lifts up to a sign. This accounts for
the determinant correction from induction in characteristic two. -/
theorem det_permutedBlockMatrix_lift
    {A : Type*} [CommMonoid A] (θ : A →* R)
    (σ : Equiv.Perm J) (D : J → Matrix I I R)
    (a : J → A) (ha : ∀ j, (D j).det = θ (a j)) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧
      (permutedBlockMatrix σ D).det = ε*θ (∏ j, a j) := by
  let ε := Equiv.Perm.sign ((Equiv.refl I).prodCongr σ)
  refine ⟨((ε : ℤ) : R), ?_, ?_⟩
  · rcases Int.units_eq_one_or ε with h | h
    · left
      simp [h]
    · right
      simp [h]
  · rw [det_permutedBlockMatrix]
    simp only [ha, ← map_prod, ε]

variable {G : Type*} [Group G]

/-- The sign contributed by a permuted block basis is a character
of the original group, through its action on the block indices. -/
def inducedBlockSign (σ : G →* Equiv.Perm J) : G →* ℤˣ :=
  let actOnBlocks : Equiv.Perm J →* Equiv.Perm (I × J) :=
    { toFun := fun σ => (Equiv.refl I).prodCongr σ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  Equiv.Perm.sign.comp (actOnBlocks.comp σ)

/-- The sign in the induced determinant can be chosen once as an
actual quadratic character, with the given block determinants. -/
theorem det_induced_blocks_with_sign_character
    (σ : G →* Equiv.Perm J)
    (D : G → J → Matrix I I R) :
    ∃ χ : G →* ℤˣ, (∀ g, χ g ^ 2 = 1) ∧
      ∀ g, (permutedBlockMatrix (σ g) (D g)).det =
        ((((χ g : ℤˣ) : ℤ) : R)) * ∏ j, (D g j).det := by
  refine ⟨inducedBlockSign (I := I) σ, ?_, ?_⟩
  · intro g
    rcases Int.units_eq_one_or (inducedBlockSign (I := I) σ g) with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  · intro g
    exact det_permutedBlockMatrix (σ g) (D g)

#print axioms det_permutedBlockMatrix
#print axioms det_permutedBlockMatrix_lift
#print axioms det_induced_blocks_with_sign_character

end LiftingCharZero.CHT
