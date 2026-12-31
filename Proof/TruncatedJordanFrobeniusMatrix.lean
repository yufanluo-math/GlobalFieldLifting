module

public import TruncatedJordanSubstitution
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


noncomputable section
set_option maxHeartbeats 4400000

namespace LiftingCharZero.TameJordan

open Polynomial Matrix Module
open scoped BigOperators MatrixGroups

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The actual monomial basis `1,t,…,t^(n-1)` of the truncated
polynomial algebra. -/
def truncatedMonomialBasis (n : ℕ) : Basis (Fin n) R (Truncated R n) :=
  (AdjoinRoot.powerBasis' (monic_X_pow n : Monic ((X : R[X]) ^ n))).basis.reindex
    (finCongr (natDegree_X_pow (R := R) (n := n)))

@[simp]
theorem truncatedMonomialBasis_apply (n : ℕ) (i : Fin n) :
    truncatedMonomialBasis R n i = truncatedRoot R n ^ i.val := by
  simp only [truncatedMonomialBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

omit [Nontrivial R] in
private theorem coeff_mod_X_pow_lt (n : ℕ) (f : R[X]) (i : Fin n) :
    (f %ₘ (X : R[X]) ^ n).coeff i.val = f.coeff i.val := by
  rw [modByMonic_eq_sub_mul_div f ((X : R[X]) ^ n), coeff_sub, coeff_X_pow_mul', if_neg (not_le.mpr i.isLt), sub_zero]

/-- The actual matrix of tame Frobenius substitution in the monomial
basis. -/
def frobeniusSubstitutionMatrix (n Q : ℕ) : Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix (truncatedMonomialBasis R n) (truncatedMonomialBasis R n)
    (frobeniusSubstitute R n Q).toLinearMap

/-- The entries are the literal coefficients in the truncated
substitution, with the source exponent on the column index. -/
theorem frobeniusSubstitutionMatrix_apply (n Q : ℕ) (i j : Fin n) :
    frobeniusSubstitutionMatrix R n Q i j = ((frobeniusPolynomial R Q) ^ j.val).coeff i.val := by
  rw [frobeniusSubstitutionMatrix, LinearMap.toMatrix_apply, truncatedMonomialBasis_apply]
  change (truncatedMonomialBasis R n).repr ((frobeniusSubstitute R n Q) (truncatedRoot R n ^ j.val)) i = _
  rw [map_pow, frobeniusSubstitute_root, frobeniusRoot_eq_aeval, ← map_pow]
  change (truncatedMonomialBasis R n).repr
    (aeval (AdjoinRoot.root ((X : R[X]) ^ n)) ((frobeniusPolynomial R Q) ^ j.val)) i = _
  rw [AdjoinRoot.aeval_eq, truncatedMonomialBasis, Basis.repr_reindex_apply]
  let i' : Fin (((X : R[X]) ^ n).natDegree) := (finCongr (natDegree_X_pow (R := R) (n := n))).symm i
  change (AdjoinRoot.powerBasisAux' _).repr (AdjoinRoot.mk _ _) i' = _
  refine (AdjoinRoot.powerBasisAux'_repr_apply_to_fun _ _ i').trans ?_
  rw [AdjoinRoot.modByMonicHom_mk]
  exact coeff_mod_X_pow_lt R n _ i

/-- Entries above the diagonal vanish in the actual monomial basis, and
its literal diagonal entries are `Q^i`. -/
theorem frobeniusSubstitutionMatrix_triangular_and_diag (n Q : ℕ) :
    (frobeniusSubstitutionMatrix R n Q).BlockTriangular OrderDual.toDual ∧
    ∀ i : Fin n, frobeniusSubstitutionMatrix R n Q i i = (Q : R) ^ i.val := by
  obtain ⟨B, hB, hB0⟩ := frobeniusPolynomial_factor R Q
  have hcoef (i j : Fin n) :
      frobeniusSubstitutionMatrix R n Q i j =
        if j.val ≤ i.val then (B ^ j.val).coeff (i.val - j.val) else 0 := by
    rw [frobeniusSubstitutionMatrix_apply, hB, mul_pow, coeff_X_pow_mul']
  exact ⟨fun i j h => by
    have hij : i.val < j.val := h
    rw [hcoef, if_neg (not_le.mpr hij)], fun i => by
    rw [hcoef, if_pos le_rfl, Nat.sub_self]
    change (Polynomial.constantCoeff (B ^ i.val)) = _
    rw [map_pow]
    exact congrArg (· ^ i.val) hB0⟩

/-- Exact determinant of the literal arithmetic substitution. -/
theorem frobeniusSubstitutionMatrix_det (n Q : ℕ) :
    (frobeniusSubstitutionMatrix R n Q).det = (Q : R) ^ (n * (n - 1) / 2) := by
  obtain ⟨htri, hdiag⟩ := frobeniusSubstitutionMatrix_triangular_and_diag R n Q
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [hdiag, Finset.prod_pow_eq_pow_sum]
  have hs : (∑ i : Fin n, i.val) = ∑ i ∈ Finset.range n, i :=
    (Finset.sum_range (n := n) (fun i : ℕ => i)).symm
  rw [hs, Finset.sum_range_id]

/-- Matrix of multiplication by the exact `1+t` in the monomial frame. -/
def truncatedUnipotentMatrix (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Algebra.leftMulMatrix (truncatedMonomialBasis R n) (1 + truncatedRoot R n)

/-- The matrix equation for arithmetic Frobenius on one actual Jordan
block, before any determinant normalization. -/
theorem frobeniusSubstitutionMatrix_intertwines (n Q : ℕ) :
    frobeniusSubstitutionMatrix R n Q * truncatedUnipotentMatrix R n =
      truncatedUnipotentMatrix R n ^ Q * frobeniusSubstitutionMatrix R n Q := by
  let b := truncatedMonomialBasis R n
  let S := (frobeniusSubstitute R n Q).toLinearMap
  let U := Algebra.lsmul R R (Truncated R n) (1 + truncatedRoot R n)
  change (LinearMap.toMatrixAlgEquiv b) S * (LinearMap.toMatrixAlgEquiv b) U =
    ((LinearMap.toMatrixAlgEquiv b) U) ^ Q * (LinearMap.toMatrixAlgEquiv b) S
  rw [← map_pow, ← map_mul, ← map_mul]
  apply congrArg (LinearMap.toMatrixAlgEquiv b)
  apply LinearMap.ext
  intro x
  rw [← map_pow (Algebra.lsmul R R (Truncated R n))]
  exact frobeniusSubstitute_unipotent_intertwine R n Q x

/-- A residue-unit tame norm makes the actual substitution matrix
invertible over the original coefficient ring. -/
def frobeniusSubstitutionGL (n Q : ℕ) (hQ : IsUnit (Q : R)) : GL (Fin n) R :=
  Matrix.GeneralLinearGroup.mk'' (frobeniusSubstitutionMatrix R n Q)
    (by rw [frobeniusSubstitutionMatrix_det]; exact hQ.pow _)

#print axioms truncatedMonomialBasis_apply
#print axioms frobeniusSubstitutionMatrix_apply
#print axioms frobeniusSubstitutionMatrix_det
#print axioms frobeniusSubstitutionMatrix_intertwines
#print axioms frobeniusSubstitutionGL

end LiftingCharZero.TameJordan
