module

public import TruncatedJordanFrobeniusMatrix

@[expose] public section


noncomputable section
set_option maxHeartbeats 4400000

namespace LiftingCharZero.TameJordan

open Polynomial Matrix
open scoped MatrixGroups

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- For invertible `Q`, the literal substitution is surjective on the
actual truncated polynomial algebra, since its actual monomial matrix
is invertible. -/
theorem frobeniusSubstitute_surjective (n Q : ℕ) (hQ : IsUnit (Q : R)) :
    Function.Surjective (frobeniusSubstitute R n Q) := by
  intro x
  let b := truncatedMonomialBasis R n
  let U := frobeniusSubstitutionGL R n Q hQ
  let y := b.equivFun.symm (U.inv *ᵥ b.equivFun x)
  refine ⟨y, b.equivFun.injective ?_⟩
  calc
    b.equivFun (frobeniusSubstitute R n Q y) = U.val *ᵥ b.equivFun y :=
      (LinearMap.toMatrix_mulVec_repr b b (frobeniusSubstitute R n Q).toLinearMap y).symm
    _ = U.val *ᵥ (U.inv *ᵥ b.equivFun x) := by rw [show b.equivFun y = _ from b.equivFun.apply_symm_apply _]
    _ = b.equivFun x := by rw [Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]

/-- For any nilpotent element `N` of an actual `R`-algebra, `N` is a
polynomial in `(1+N)^Q−1` when `Q` is invertible. This is the exact
algebraic substitution-inversion used for centralizers. -/
theorem exists_polynomial_in_frobeniusPower_difference (n Q : ℕ) (hQ : IsUnit (Q : R))
    {B : Type*} [Ring B] [Algebra R B] (N : B) (hn : N ^ n = 0) :
    ∃ p : R[X], aeval (((1 + N) ^ Q) - 1) p = N := by
  obtain ⟨y, hy⟩ := frobeniusSubstitute_surjective R n Q hQ (truncatedRoot R n)
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective y
  refine ⟨p, ?_⟩
  rw [← hp] at hy
  change AdjoinRoot.liftAlgHom _ (Algebra.ofId R (Truncated R n)) _ _
    (AdjoinRoot.mk _ p) = AdjoinRoot.root _ at hy
  rw [AdjoinRoot.liftAlgHom_mk] at hy
  change aeval (frobeniusRoot R n Q) p = _ at hy
  rw [frobeniusRoot_eq_aeval, ← aeval_comp] at hy
  change aeval (AdjoinRoot.root ((X : R[X]) ^ n)) (p.comp (frobeniusPolynomial R Q)) = _ at hy
  rw [AdjoinRoot.aeval_eq, ← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_mk] at hy
  obtain ⟨q, hq⟩ := hy
  have h0 : aeval N ((p.comp (frobeniusPolynomial R Q)) - X) = 0 := by
    rw [hq, map_mul, map_pow, aeval_X, hn, zero_mul]
  rw [map_sub, aeval_comp, aeval_X, sub_eq_zero] at h0
  simpa only [frobeniusPolynomial, map_sub, map_pow, map_add, map_one, aeval_X] using h0

omit [Nontrivial R] in
private theorem Commute.polynomial_aeval {B : Type*} [Ring B] [Algebra R B]
    {x y : B} (h : Commute x y) (p : R[X]) : Commute x (aeval y p) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | monomial n a =>
    rw [aeval_monomial]
    have ha : Commute x (algebraMap R B a) := (Algebra.commutes a x).symm
    exact ha.mul_right (h.pow_right n)

/-- The original Jordan unipotent and its arithmetic Frobenius power
have exactly the same commutant if `Q` is a unit. -/
theorem commute_unipotent_pow_iff {B : Type*} [Ring B] [Algebra R B] (N C : B)
    (n Q : ℕ) (hn : N ^ n = 0) (hQ : IsUnit (Q : R)) :
    Commute C ((1 + N) ^ Q) ↔ Commute C (1 + N) := by
  refine ⟨fun h => ?_, fun h => h.pow_right Q⟩
  obtain ⟨p, hp⟩ := exists_polynomial_in_frobeniusPower_difference R n Q hQ N hn
  have h' : Commute C (((1 + N) ^ Q) - 1) := h.sub_right (Commute.one_right C)
  have hc : Commute C N := by rw [← hp]; exact Commute.polynomial_aeval R h' p
  exact (Commute.one_right C).add_right hc

#print axioms frobeniusSubstitute_surjective
#print axioms exists_polynomial_in_frobeniusPower_difference
#print axioms commute_unipotent_pow_iff

end LiftingCharZero.TameJordan
