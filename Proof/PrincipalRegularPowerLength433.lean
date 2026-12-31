module

public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Length

@[expose] public section


/-! The successive quotients by a principal nonzerodivisor form short exact
sequences. The formula uses extended natural numbers, so it also applies
when the first quotient has infinite length. -/

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable {R : Type*} [CommRing R]

private abbrev principal433 (z : R) : Ideal R := Ideal.span {z}

private def principalPowerMul433 (z : R) (n : ℕ) :
    (R ⧸ principal433 z ^ n) →ₗ[R] (R ⧸ principal433 z ^ (n + 1)) :=
  Submodule.mapQ _ _ (LinearMap.mulLeft R z) <| by
    intro x hx
    change z * x ∈ principal433 z ^ (n + 1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) hx

@[simp] private theorem principalPowerMul433_mk (z : R) (n : ℕ) (x : R) :
    principalPowerMul433 z n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (z * x) := rfl

private theorem principalPowerMul433_injective (z : R) (n : ℕ)
    (hz : z ∈ nonZeroDivisors R) : Function.Injective (principalPowerMul433 z n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [principalPowerMul433_mk, Ideal.Quotient.eq_zero_iff_mem] at ha
  change z * x ∈ (Ideal.span ({z} : Set R)) ^ (n + 1) at ha
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  obtain ⟨y, hy⟩ := ha
  have hcancel : z * (x - z ^ n * y) = 0 := by
    rw [mul_sub, ← mul_assoc z, ← pow_succ', hy, sub_self]
  have hx : x = z ^ n * y := sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hz _ hcancel)
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change x ∈ (Ideal.span ({z} : Set R)) ^ n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact ⟨y, hx⟩

private theorem principalPowerExact433 (z : R) (n : ℕ) :
    Function.Exact (principalPowerMul433 z n)
      (Submodule.factor (Ideal.pow_le_self (I := principal433 z) (Nat.succ_ne_zero n))) := by
  let hle : principal433 z ^ (n + 1) ≤ principal433 z :=
    Ideal.pow_le_self (Nat.succ_ne_zero n)
  intro b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
  change Ideal.Quotient.mk (principal433 z) x = 0 ↔
    Ideal.Quotient.mk (principal433 z ^ (n + 1)) x ∈ Set.range (principalPowerMul433 z n)
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact ⟨Ideal.Quotient.mk _ y, principalPowerMul433_mk z n y⟩
  · rintro ⟨a, ha⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [principalPowerMul433_mk] at ha
    have heq : Ideal.Quotient.mk (principal433 z) (z * y) =
        Ideal.Quotient.mk (principal433 z) x :=
      Ideal.Quotient.eq.mpr (hle (Ideal.Quotient.eq.mp ha))
    have hz : z * y ∈ principal433 z := Ideal.mem_span_singleton.mpr (dvd_mul_right z y)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (heq.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz))

/-- For a nonzerodivisor `z`, multiplication by `z` and quotient reduction
give the recurrence for the lengths of successive principal power quotients. -/
theorem length_quotient_principal_pow_succ433 (z : R) (n : ℕ) (hz : z ∈ nonZeroDivisors R) :
    Module.length R (R ⧸ (Ideal.span ({z} : Set R)) ^ (n + 1)) =
      Module.length R (R ⧸ (Ideal.span ({z} : Set R)) ^ n) +
        Module.length R (R ⧸ Ideal.span ({z} : Set R)) := by
  let hle : principal433 z ^ (n + 1) ≤ principal433 z :=
    Ideal.pow_le_self (Nat.succ_ne_zero n)
  exact Module.length_eq_add_of_exact (principalPowerMul433 z n) (Submodule.factor hle)
    (principalPowerMul433_injective z n hz) (Submodule.factor_surjective hle) (principalPowerExact433 z n)

/-- The length of `R/(z^n)` is `n` times the length of `R/(z)` whenever `z`
is a nonzerodivisor, including the zeroth power. -/
theorem length_quotient_principal_pow433 (z : R) (hz : z ∈ nonZeroDivisors R) (n : ℕ) :
    Module.length R (R ⧸ Ideal.span ({z ^ n} : Set R)) =
      (n : ℕ∞) * Module.length R (R ⧸ Ideal.span ({z} : Set R)) := by
  rw [← Ideal.span_singleton_pow]
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Nat.cast_zero, zero_mul]
    exact Module.length_eq_zero
  | succ n ih =>
    rw [length_quotient_principal_pow_succ433 z n hz, ih, Nat.cast_succ, add_mul, one_mul]

#print axioms length_quotient_principal_pow_succ433
#print axioms length_quotient_principal_pow433

end LiftingCharZero.PadicFixedDeterminant
