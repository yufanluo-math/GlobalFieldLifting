module

public import IntegralPrincipalIdealNorm
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Polynomial

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_pow_sub_one_le (x : K) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  rw [← geom_sum_mul x n, norm_mul]
  have hs : ‖∑ i ∈ Finset.range n, x ^ i‖ ≤ 1 := by
    apply norm_sum_le_bound_of_ultrametric _ _ _ zero_le_one
    intro i _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_eq (one_mul _)

/-- A primitive prime-power root of unity in a nonarchimedean normed field
has the exact cyclotomic depth obtained by evaluating its cyclotomic
polynomial at one. -/
theorem norm_primitive_prime_power_sub_one_totient (p k : ℕ) [Fact p.Prime]
    (ζ : K) (hζ : IsPrimitiveRoot ζ (p ^ (k+1))) :
    ‖ζ - 1‖ ^ (p ^ (k+1)).totient = ‖(p : K)‖ := by
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ (k+1) := pow_pos hp.pos _
  let : NeZero (p ^ (k+1)) := ⟨hN.ne'⟩
  have hv (μ : K) (hμ : IsPrimitiveRoot μ (p ^ (k+1))) : ‖μ‖ ≤ 1 := by
    have h1 : ‖μ‖ ^ (p ^ (k+1)) = 1 := by rw [← norm_pow, hμ.pow_eq_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp h1).le
  have hkey : ∀ μ ∈ primitiveRoots (p ^ (k+1)) K, ‖1 - μ‖ = ‖ζ - 1‖ := by
    intro μ hμ
    rw [mem_primitiveRoots hN] at hμ
    rw [norm_sub_rev]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    apply le_antisymm
    · rw [← hi]
      exact norm_pow_sub_one_le ζ (hv ζ hζ) i
    · rw [← hj]
      exact norm_pow_sub_one_le μ (hv μ hμ) j
  have heval : (p : K) = ∏ μ ∈ primitiveRoots (p ^ (k+1)) K, (1 - μ) := by
    have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at h
    simpa using h
  rw [heval, norm_prod, Finset.prod_congr rfl hkey, Finset.prod_const, hζ.card_primitiveRoots]

/-- The prime has exactly the required cyclotomic depth in the integral ring,
so the truncation modulo the corresponding uniformizer power kills it. -/
theorem natCast_mem_integral_cyclotomic_power (p k : ℕ) [Fact p.Prime]
    (π : ultrametricIntegralRing K) (hπ : IsPrimitiveRoot ((π : K) + 1) (p ^ (k+1))) :
    (p : ultrametricIntegralRing K) ∈ Ideal.span ({π ^ (p ^ (k+1)).totient} : Set (ultrametricIntegralRing K)) := by
  apply (mem_integral_span_singleton_iff_norm_le _ _).mpr
  change ‖(p : K)‖ ≤ ‖(π : K) ^ (p ^ (k+1)).totient‖
  rw [norm_pow]
  have h := norm_primitive_prime_power_sub_one_totient p k ((π : K)+1) hπ
  rw [add_sub_cancel_right] at h
  exact h.symm.le

/-- Two higher prime-power layers suffice to send the old cyclotomic
uniformizer into the new uniformizer cube, for every prime including two. -/
theorem integral_cyclotomic_uniformizer_in_later_cube (p k : ℕ) [Fact p.Prime]
    (a b : ultrametricIntegralRing K)
    (ha : IsPrimitiveRoot ((a : K) + 1) (p ^ (k+1)))
    (hb : IsPrimitiveRoot ((b : K) + 1) (p ^ (k+2+1))) :
    a ∈ Ideal.span ({b ^ 3} : Set (ultrametricIntegralRing K)) := by
  have hp : p.Prime := Fact.out
  let e := (p ^ (k+1)).totient
  have he : e ≠ 0 := (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  have hscale : (p ^ (k+2+1)).totient = p^2 * e := by
    dsimp [e]
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_add]
    ring
  have h1 := norm_primitive_prime_power_sub_one_totient p k ((a : K)+1) ha
  have h2 := norm_primitive_prime_power_sub_one_totient p (k+2) ((b : K)+1) hb
  rw [add_sub_cancel_right] at h1 h2
  have huv : ‖(a : K)‖ = ‖(b : K)‖ ^ (p^2) := by
    apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) he).mp
    rw [← pow_mul, ← hscale, h2]
    exact h1
  apply (mem_integral_span_singleton_iff_norm_le _ _).mpr
  change ‖(a : K)‖ ≤ ‖(b : K) ^ (3 : ℕ)‖
  rw [norm_pow, huv]
  have h3 : 3 ≤ p ^ 2 := by nlinarith [hp.two_le]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_integral_element K b) h3

omit [NormedField K] [IsUltrametricDist K] in
/-- The explicit exponent in the cyclotomic truncation can be chosen
strictly larger than twice any prescribed Jacobian depth. -/
theorem cyclotomic_truncation_depth_gt_twice (p k m : ℕ) [Fact p.Prime] (hk : 2*m ≤ k) :
    2*m < (p ^ (k+1)).totient := by
  have hp : p.Prime := Fact.out
  have hp2 := hp.two_le
  rw [Nat.totient_prime_pow_succ hp]
  exact (hk.trans_lt (Nat.lt_pow_self hp.one_lt)).trans_le
    (Nat.le_mul_of_pos_right _ (by omega : 0 < p - 1))

#print axioms norm_primitive_prime_power_sub_one_totient
#print axioms natCast_mem_integral_cyclotomic_power
#print axioms integral_cyclotomic_uniformizer_in_later_cube
#print axioms cyclotomic_truncation_depth_gt_twice

end LiftingCharZero.PadicFixedDeterminant
