module

public import CyclotomicIntegralField433
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

local notation "W" => WittVector p k
local notation "K" => FractionRing W

/-- No rational prime vanishes in the actual Witt ring. Reduction of
a vanishing prime forces it to be the Witt prime, which is nonzero. -/
theorem witt_charZero433 : CharZero W := by
  rw [CharZero.charZero_iff_forall_prime_ne_zero]
  intro q hq hq0
  have hqk := congrArg (WittVector.constantCoeff : W →+* k) hq0
  rw [map_natCast, map_zero] at hqk
  have hd := (CharP.cast_eq_zero_iff k p q).mp hqk
  have heq : p = q := ((Nat.dvd_prime hq).mp hd).resolve_left (Fact.out : p.Prime).ne_one
  exact WittVector.p_nonzero p k (heq.symm ▸ hq0)

theorem wittFraction_charZero433 : CharZero K :=
  letI : CharZero W := witt_charZero433 p k
  charZero_of_injective_algebraMap (IsFractionRing.injective W K)

variable [Finite k]

/-- The required roots of unity and the integral-closure coordinates live
in a finite extension of the actual Witt fraction field. -/
theorem exists_actual_witt_cyclotomic_field433 (n : ℕ) :
    ∃ (E : Type u) (_ : Field E) (_ : CharZero E) (_ : Algebra K E) (_ : Module.Finite K E),
      letI : Algebra W E := ((algebraMap K E).comp (algebraMap W K)).toAlgebra
      ∃ π : E, IsPrimitiveRoot (π + 1) (p ^ (n + 1)) ∧
        integralClosure W E = Algebra.adjoin W ({π} : Set E) := by
  let : CharZero K := wittFraction_charZero433 p k
  exact exists_cyclotomic_integral_field433 W K p n (WittVector.irreducible (k := k) p).prime

#print axioms witt_charZero433
#print axioms wittFraction_charZero433
#print axioms exists_actual_witt_cyclotomic_field433

end LiftingCharZero.PadicFixedDeterminant
