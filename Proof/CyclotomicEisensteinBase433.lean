module

public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section


noncomputable section

open scoped Polynomial

namespace LiftingCharZero.PadicFixedDeterminant

open Polynomial Ideal

/-- The shifted prime-power cyclotomic polynomial is Eisenstein after
passing to any domain in which the prime integer remains prime. -/
theorem cyclotomic_shift_isEisensteinAt_prime_natCast433
    {R : Type*} [CommRing R] [IsDomain R] (p n : ℕ) [Fact p.Prime]
    (hp : Prime (p : R)) :
    ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).IsEisensteinAt
      (Ideal.span ({(p : R)} : Set R)) := by
  let f := (cyclotomic (p ^ (n + 1)) R).comp (X + 1)
  let P := Ideal.span ({(p : R)} : Set R)
  have hm : f.Monic := by
    change ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).Monic
    rw [show (X + 1 : R[X]) = X + C 1 by simp]
    refine (cyclotomic.monic _ R).comp (monic_X_add_C 1) ?_
    rw [natDegree_X_add_C]
    exact Nat.one_ne_zero
  have hP : P.IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hZ := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).isWeaklyEisensteinAt
  have hmap := hZ.map (Int.castRingHom R)
  have hnat : (Int.castRingHom R) (p : ℤ) = (p : R) := map_natCast _ _
  have hweak : f.IsWeaklyEisensteinAt P := by
    simpa only [Polynomial.map_comp, map_cyclotomic_int, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton, hnat,
      f, P] using hmap
  apply hm.isEisensteinAt_of_mem_of_notMem hP.ne_top hweak.mem
  have hzero : f.coeff 0 = (p : R) := by
    change ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).coeff 0 = (p : R)
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
      eval_one_cyclotomic_prime_pow]
  rw [hzero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  intro h
  obtain ⟨r, hr⟩ := h
  have hu : (p : R) * r = 1 := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      (p : R) * ((p : R) * r) = (p : R) ^ 2 * r := by rw [pow_two, mul_assoc]
      _ = (p : R) := hr.symm
      _ = (p : R) * 1 := (mul_one _).symm
  exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, hu⟩)

#print axioms cyclotomic_shift_isEisensteinAt_prime_natCast433

end LiftingCharZero.PadicFixedDeterminant
