module

public import CyclotomicEisensteinBase433
public import EisensteinIntegralClosure433
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section


noncomputable section

open scoped Polynomial

namespace LiftingCharZero.PadicFixedDeterminant

open Polynomial

set_option maxHeartbeats 3600000

universe u v

/-- Construct the finite cyclotomic extension through the actual quotient
of the fraction-field polynomial ring. Its integer ring is generated over
the DVR by the actual cyclotomic coordinate. -/
theorem exists_cyclotomic_integral_field433
    (R : Type u) (K : Type v) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsIntegrallyClosed R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    (p n : ℕ) [Fact p.Prime] (hp : Prime (p : R)) :
    ∃ (E : Type v) (_ : Field E) (_ : CharZero E) (_ : Algebra K E) (_ : Module.Finite K E),
      letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
      ∃ π : E, IsPrimitiveRoot (π + 1) (p ^ (n + 1)) ∧
        integralClosure R E = Algebra.adjoin R ({π} : Set E) := by
  let f := (cyclotomic (p ^ (n + 1)) R).comp (X + 1)
  let fK := f.map (algebraMap R K)
  have hN : 0 < p ^ (n + 1) := pow_pos (Fact.out : Nat.Prime p).pos _
  have hmon : f.Monic := by
    change ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).Monic
    rw [show (X + 1 : R[X]) = X + C 1 by simp]
    refine (cyclotomic.monic _ R).comp (monic_X_add_C 1) ?_
    rw [natDegree_X_add_C]
    exact Nat.one_ne_zero
  have hdeg : 0 < f.natDegree := by
    change 0 < ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).natDegree
    rw [show (X + 1 : R[X]) = X + C 1 by simp, natDegree_comp, natDegree_X_add_C, mul_one,
      natDegree_cyclotomic]
    exact Nat.totient_pos.mpr hN
  have hei : f.IsEisensteinAt (Ideal.span ({(p : R)} : Set R)) :=
    cyclotomic_shift_isEisensteinAt_prime_natCast433 p n hp
  have hirr : Irreducible f := hei.irreducible ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    hmon.isPrimitive hdeg
  have hirrK : Irreducible fK := (hmon.irreducible_iff_irreducible_map_fraction_map).mp hirr
  let : Fact (Irreducible fK) := ⟨hirrK⟩
  let E := AdjoinRoot fK
  let : Field E := inferInstanceAs (Field (AdjoinRoot fK))
  let : Algebra K E := inferInstanceAs (Algebra K (AdjoinRoot fK))
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let Acan : Algebra R E := inferInstanceAs (Algebra R (AdjoinRoot fK))
  let : Algebra R E := Acan
  let : IsScalarTower R K E := inferInstanceAs (IsScalarTower R K (AdjoinRoot fK))
  let B : PowerBasis K E := AdjoinRoot.powerBasis hirrK.ne_zero
  let : Module.Finite K E := B.finite
  have hrootK : aeval B.gen fK = 0 := by
    change aeval (AdjoinRoot.root fK) fK = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hroot : aeval B.gen f = 0 := by
    rw [← aeval_map_algebraMap K]
    exact hrootK
  have hgen : IsIntegral R B.gen := ⟨f, hmon, hroot⟩
  have hmonK : fK.Monic := hmon.map _
  have hmin : minpoly R B.gen = f := by
    apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hgen]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hmonK hirrK.ne_zero
  have hζ : IsPrimitiveRoot (B.gen + 1) (p ^ (n + 1)) := by
    apply (isRoot_cyclotomic_iff_charZero hN).mp
    rw [Polynomial.IsRoot.def]
    rw [aeval_def, eval₂_eq_eval_map] at hroot
    change eval B.gen (((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).map (algebraMap R E)) = 0 at hroot
    rw [Polynomial.map_comp, map_cyclotomic, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, eval_comp, eval_add, eval_X, eval_one] at hroot
    exact hroot
  have hclosure : integralClosure R E = Algebra.adjoin R ({B.gen} : Set E) :=
    integralClosure_eq_adjoin_of_eisenstein_powerBasis433 B _ hp hgen (hmin.symm ▸ hei)
  have hmapCan (r : R) : algebraMap R E r = algebraMap K E (algebraMap R K r) :=
    IsScalarTower.algebraMap_apply R K E r
  let Acomp := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have heq : Acan = Acomp := by
    apply Algebra.algebra_ext
    intro r
    exact hmapCan r
  let statement (A₀ : Algebra R E) : Prop :=
    letI := A₀
    integralClosure R E = Algebra.adjoin R ({B.gen} : Set E)
  have hAcan : statement Acan := hclosure
  have hAcomp : statement Acomp := heq ▸ hAcan
  exact ⟨E, inferInstance, inferInstance, inferInstance, B.finite, B.gen, hζ, hAcomp⟩

#print axioms exists_cyclotomic_integral_field433

end LiftingCharZero.PadicFixedDeterminant
