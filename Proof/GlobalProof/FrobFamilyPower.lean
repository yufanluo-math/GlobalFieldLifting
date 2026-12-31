module

public import NewProof.GradedRegularMatrix

@[expose] public section


/-!
# The geometric sum and the valuation of a power in Lemma 8.1

The argument works at 2 as soon as the starting valuation exceeds that
of 2. The geometric sum is congruent to the exponent modulo Q - 1.
-/
noncomputable section
namespace GlobalProof.FF.FrobFamily
open IsDiscreteValuationRing NewProof.Graded
set_option maxHeartbeats 950000
set_option maxRecDepth 8000
variable {R : Type*} [CommRing R]

theorem geometric_congr (x : R) (m : ℕ) :
    x - 1 ∣ (∑ i ∈ Finset.range m, x^i) - (m:R) := by
  let I : Ideal R := Ideal.span {x - 1}
  let r := Ideal.Quotient.mk I
  have h : r x = 1 := by
    rw [← sub_eq_zero,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change r _ = 0
  simp only [map_sub,map_sum,map_pow,h,one_pow,map_natCast,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,sub_self]

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem one_step {x : R} {m : ℕ} (hi : addVal R (m:R) < addVal R (x-1)) :
    addVal R (x^m-1) = addVal R (x-1) + addVal R (m:R) := by
  let S := ∑ i ∈ Finset.range m, x^i
  have hd : addVal R (x-1) ≤ addVal R (S-(m:R)) := addVal_le_iff_dvd.mpr (geometric_congr _ _)
  have he := (addVal R).map_add_eq_of_lt_left (hi.trans_le hd)
  rw [add_sub_cancel] at he
  rw [← geom_sum_mul,addVal_mul,he,add_comm]

variable {p e : ℕ} [Fact p.Prime]

theorem nat_value {m : ℕ} (he : 0 < e) (hp : addVal R (p:R) = e) (hm : ¬ p ∣ m) :
    addVal R (m:R) = 0 := by
  have hc : IsCoprime (p:R) (m:R) := by
    simpa only [map_natCast] using
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).isCoprime.map (Int.castRingHom R))
  rcases le_total (addVal R (p:R)) (addVal R (m:R)) with h|h
  · have h0 := addVal_eq_zero_iff.mpr (hc.isUnit_of_dvd (addVal_le_iff_dvd.mp h))
    rw [hp] at h0
    exact (he.ne' (by exact_mod_cast h0)).elim
  exact addVal_eq_zero_iff.mpr (hc.symm.isUnit_of_dvd (addVal_le_iff_dvd.mp h))

/-- The lifting-the-exponent identity, proved without a binomial expansion. -/
theorem power_gap (he : 0 < e) (hp : addVal R (p:R) = e) {m : ℕ} (hm : 0 < m)
    {x : R} (hx : (e : ℕ∞) < addVal R (x-1)) :
    addVal R (x^m-1) = addVal R (x-1) + addVal R (m:R) := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : p ∣ m
    · have hlt := Nat.div_lt_self hm (Fact.out : p.Prime).one_lt
      have eq : p * (m / p) = m := Nat.mul_div_cancel' h
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm h) (Fact.out : p.Prime).pos
      have hz := hx.trans_le (addVal_le_iff_dvd.mpr (sub_one_dvd_pow_sub_one x p))
      calc
        addVal R (x^m-1) = addVal R ((x^p)^(m/p)-1) := by rw [← pow_mul,eq]
        _ = addVal R (x^p-1) + addVal R ((m/p:ℕ):R) := ih _ hlt hpos hz
        _ = addVal R (x-1) + addVal R (m:R) := by
          rw [one_step (x:=x) (m:=p) (by rw [hp]; exact hx), add_assoc, ← addVal_mul,
            ← Nat.cast_mul,eq]
    · exact one_step (by rw [nat_value he hp h]; exact lt_trans (by exact_mod_cast he) hx)

#print axioms power_gap
end GlobalProof.FF.FrobFamily
end
