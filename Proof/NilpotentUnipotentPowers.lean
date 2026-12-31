module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Tactic

@[expose] public section


noncomputable section
set_option maxHeartbeats 6500000

namespace LiftingCharZero.TameJordan

open scoped BigOperators

variable {A : Type*} [CommRing A]

/-- In the reduction modulo a power of the coefficient prime, every
unipotent unit has p-power order. This includes arbitrary commutative
truncated polynomial rings over such a reduction. -/
theorem unipotent_p_power_of_char_dvd {p a d : ℕ} (hp : p.Prime) (hpa : (p : A) ^ a = 0)
    (x : A) (hx : x ^ d = 0) : ∃ m : ℕ, (1 + x) ^ p ^ m = 1 := by
  let J := Ideal.span ({(p : A)} : Set A)
  let red := Ideal.Quotient.mk J
  have hpred : red (p : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hpred' : (p : A ⧸ J) = 0 := (map_natCast red p).symm.trans hpred
  have hd : ∀ b : ℕ, b ≤ p ^ b := by
    intro b
    induction b with
    | zero => exact Nat.zero_le _
    | succ b ih =>
      rw [pow_succ]
      have hpos : 1 ≤ p ^ b := Nat.succ_le_of_lt (pow_pos hp.pos _)
      calc
        b + 1 ≤ p ^ b + p ^ b := Nat.add_le_add ih hpos
        _ = p ^ b * 2 := by rw [mul_two]
        _ ≤ p ^ b * p := Nat.mul_le_mul_left _ hp.two_le
  obtain ⟨v, hv⟩ := (Commute.one_left x).exists_add_pow_prime_pow_eq hp d
  have h₀ : (p : A) ∣ ((1 + x) ^ p ^ d - 1) := by
    refine ⟨x * v, ?_⟩
    rw [hv, one_pow, pow_eq_zero_of_le (hd d) hx, add_zero, add_sub_cancel_left]
    ring
  have step {y : A} {j : ℕ} (hj : 1 ≤ j) (hy : (p : A) ^ j ∣ (y - 1)) :
      (p : A) ^ (j + 1) ∣ (y ^ p - 1) := by
    obtain ⟨v, hv⟩ := hy
    have hy₀ : red y = 1 := by
      have he := congrArg red hv
      rw [map_sub, map_one, map_mul, map_pow, hpred, zero_pow (Nat.ne_zero_of_lt hj), zero_mul] at he
      exact sub_eq_zero.mp he
    let G := ∑ i ∈ Finset.range p, y ^ i
    have hG : red G = 0 := by
      change red (∑ i ∈ Finset.range p, y ^ i) = 0
      simp only [map_sum, map_pow, hy₀, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hpred']
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hG)
    refine ⟨v * w, ?_⟩
    rw [← mul_geom_sum, show (∑ i ∈ Finset.range p, y ^ i) = G from rfl, hv, hw, pow_succ]
    ring
  have hh (b : ℕ) : (p : A) ^ (b + 1) ∣ ((1 + x) ^ p ^ (d + b) - 1) := by
    induction b with
    | zero =>
      rw [Nat.add_zero, pow_one]
      exact h₀
    | succ b ih =>
      change (p : A) ^ (b + 1 + 1) ∣ ((1 + x) ^ p ^ (d + b + 1) - 1)
      rw [pow_succ p (d + b), pow_mul]
      exact step (by omega : 1 ≤ b + 1) ih
  obtain ⟨t, ht⟩ := hh a
  refine ⟨d + a, sub_eq_zero.mp ?_⟩
  rw [ht, pow_succ, hpa, zero_mul, zero_mul]

#print axioms unipotent_p_power_of_char_dvd

end LiftingCharZero.TameJordan
