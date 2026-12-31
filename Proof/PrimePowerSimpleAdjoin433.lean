module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.KummerPolynomial

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Polynomial

/-- An element outside the base field whose prime power already lies in
the base field gives a simple extension of exactly that prime degree. -/
theorem finrank_simple_adjoin_of_prime_pow433
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [ExpChar L p] (hp : p.Prime)
    (x : L) (hx : x ∉ Set.range (algebraMap F L))
    (a : F) (ha : x ^ p = algebraMap F L a) :
    Module.finrank F (IntermediateField.adjoin F {x}) = p := by
  have hpowers (b : F) (hb : b ^ p = a) : False := by
    apply hx
    refine ⟨b, frobenius_inj L p ?_⟩
    change (algebraMap F L b) ^ p = x ^ p
    rw [← map_pow, hb, ha]
  have hIrred : Irreducible ((X : F[X]) ^ p - C a) :=
    (X_pow_sub_C_irreducible_iff_of_prime hp).2 hpowers
  have hMonic : ((X : F[X]) ^ p - C a).Monic := monic_X_pow_sub_C a hp.ne_zero
  have hRoot : aeval x ((X : F[X]) ^ p - C a) = 0 := by
    simp [ha]
  have hIntegral : IsIntegral F x := ⟨_, hMonic, hRoot⟩
  have hMinpoly := minpoly.eq_of_irreducible_of_monic hIrred hRoot hMonic
  rw [IntermediateField.adjoin.finrank hIntegral, ← hMinpoly,
    natDegree_sub_C, natDegree_X_pow]

#print axioms finrank_simple_adjoin_of_prime_pow433

end LiftingCharZero.PadicFixedDeterminant
