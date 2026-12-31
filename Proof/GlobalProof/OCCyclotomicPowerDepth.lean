module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section


/-! Exact depth growth for the natural arithmetic Frobenius powers.
The binomial estimate uses depth at least two for the prime two. -/

namespace GlobalProof.OC.CyclotomicPowerDepth

variable (p : ℕ) [Fact p.Prime]

theorem depth_inequality {m : ℕ} (hm : 0 < m) (hm₂ : p = 2 → 2 ≤ m) :
    m + 2 ≤ p * m := by
  by_cases hp₂ : p = 2
  · have := hm₂ hp₂
    rw [hp₂]
    omega
  · have hp₃ : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    calc
      m + 2 ≤ 3 * m := by omega
      _ ≤ p * m := Nat.mul_le_mul_right m hp₃

/-- A prime power of an element at depth `m` has exact depth `m+j`. -/
theorem depth_of_one_add {m c : ℕ} (hm : 0 < m) (hm₂ : p = 2 → 2 ≤ m)
    (hc : ¬ p ∣ c) (j : ℕ) :
    padicValNat p ((1 + p ^ m * c) ^ (p ^ j) - 1) = m + j := by
  have hp : p.Prime := Fact.out
  have hd : p * p ^ m * p ∣ (p ^ m) ^ p := by
    rw [← pow_succ', ← pow_succ, ← pow_mul]
    exact pow_dvd_pow _ (by simpa [Nat.add_assoc, Nat.mul_comm] using depth_inequality p hm hm₂)
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (R := ℕ)
    (u := p ^ m) (v := p) hp (dvd_pow_self _ hm.ne') hd c j
  have hyn : ¬ p ∣ c + p * y := fun h => hc (by
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h (dvd_mul_right p y))
  have hy₀ : c + p * y ≠ 0 := fun h => hyn (h ▸ dvd_zero p)
  rw [hy, Nat.add_sub_cancel_left]
  change padicValNat p (p ^ j * p ^ m * (c + p * y)) = m + j
  rw [← pow_add, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hy₀,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hyn, add_zero, add_comm j m]

/-- A natural Frobenius power admits the exact principal-unit coordinate
needed by the finite residue-ring calculation. -/
theorem exists_depth_coefficient (u : ℕ) (hu : 1 < u) (hpu : p ∣ u - 1)
    (hpu₂ : p = 2 → 4 ∣ u - 1) :
    ∃ c : ℕ, let m := padicValNat p (u - 1)
      0 < m ∧ (p = 2 → 2 ≤ m) ∧ ¬ p ∣ c ∧ u = 1 + p ^ m * c := by
  have hu₀ := Nat.sub_ne_zero_of_lt hu
  let m := padicValNat p (u - 1)
  obtain ⟨c, hc⟩ := (pow_padicValNat_dvd : p ^ m ∣ u - 1)
  have hm : 0 < m := (padicValNat_dvd_iff_le hu₀).1 (by simpa using hpu)
  have hm₂ : p = 2 → 2 ≤ m := by
    intro h
    apply (padicValNat_dvd_iff_le hu₀).1
    simpa [h] using hpu₂ h
  have hcp : ¬ p ∣ c := by
    rintro ⟨d, hd⟩
    apply pow_succ_padicValNat_not_dvd (p := p) hu₀
    refine ⟨d, ?_⟩
    calc
      u - 1 = p ^ m * c := hc
      _ = p ^ (m + 1) * d := by rw [hd, pow_succ, mul_assoc]
  exact ⟨c, hm, hm₂, hcp, by omega⟩

theorem depth_of_power (u : ℕ) (hu : 1 < u) (hpu : p ∣ u - 1)
    (hpu₂ : p = 2 → 4 ∣ u - 1) (j : ℕ) :
    padicValNat p (u ^ (p ^ j) - 1) = padicValNat p (u - 1) + j := by
  obtain ⟨c, hm, hm₂, hc, he⟩ := exists_depth_coefficient p u hu hpu hpu₂
  conv_lhs => rw [he]
  exact depth_of_one_add p hm hm₂ hc j

#print axioms depth_of_one_add
#print axioms exists_depth_coefficient
#print axioms depth_of_power

end GlobalProof.OC.CyclotomicPowerDepth
