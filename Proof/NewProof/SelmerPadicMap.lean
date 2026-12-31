module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Uniqueness of the scalar map from the p-adics

Adapted from the earlier proof module MainNumberPlaceDegreeComparison433.
The Hensel test proves the assertion for *any* algebra structure,
without a continuity condition on its scalar homomorphism.
-/
noncomputable section
namespace NewProof.Selmer.Number
open scoped Padic WithZero
set_option maxHeartbeats 650000

section Integral
open Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The principal unit used to test integrality is a power of any
prescribed order prime to p. -/
theorem padicRoot (x : ℤ_[p]) (m : ℕ) (cop : p.Coprime m) :
    ∃ y : ℤ_[p], y ^ m = 1 + p * x ^ m := by
  let f : Polynomial ℤ_[p] := X ^ m - C (1 + p * x ^ m)
  have value : aeval (1 : ℤ_[p]) f = -((p : ℤ_[p]) * x ^ m) := by
    simp [f]
  have deriv : aeval (1 : ℤ_[p]) (derivative f) = (m : ℤ_[p]) := by
    unfold f
    rw [map_sub, derivative_X_pow, derivative_C]
    simp
  have bound : ‖aeval (1 : ℤ_[p]) f‖ < ‖aeval (1 : ℤ_[p]) (derivative f)‖ ^ 2 := by
    rw [value, norm_neg, deriv, PadicInt.norm_natCast_eq_one_iff.mpr cop, one_pow]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr (dvd_mul_right _ _)
  obtain ⟨y, hy, _⟩ := hensels_lemma bound
  exact ⟨y, sub_eq_zero.mp (by simpa only [f, map_sub, map_pow, aeval_X, aeval_C,
    Algebra.algebraMap_self_apply] using hy)⟩

variable {F : Type} [Field F] [CharZero F] (v : Valuation F ℤᵐ⁰) (hp : v (p : F) < 1)

include hp in
/-- Every abstract homomorphism of p-adic integers into this discretely
valued field has integral image. -/
theorem padicIntegral (f : ℤ_[p] →+* F) (x : ℤ_[p]) :
    v (f x) ≤ 1 := by
  by_contra! hx
  have pn : v (p : F) ≠ 0 :=
    v.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have xn : v (f x) ≠ 0 := (zero_lt_one.trans hx).ne'
  have pg : WithZero.log (v (p : F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp pn).mpr hp
  have xg : 0 < WithZero.log (v (f x)) :=
    (WithZero.lt_log_iff_exp_lt xn).mpr hx
  obtain ⟨m, big, prime⟩ :=
    Nat.exists_infinite_primes (p + (WithZero.log (v (p : F))).natAbs + 1)
  have mp : p < m := by omega
  have enough : -WithZero.log (v (p : F)) < (m : ℤ) := by omega
  obtain ⟨y, hy⟩ := padicRoot x m
    ((Nat.coprime_primes (Fact.out : p.Prime) prime).mpr mp.ne)
  have high : v (1 : F) < v ((p : F) * f x ^ m) := by
    rw [map_one, map_mul, map_pow]
    apply (WithZero.lt_log_iff_exp_lt (mul_ne_zero pn (pow_ne_zero m xn))).mp
    rw [WithZero.log_mul pn (pow_ne_zero m xn), WithZero.log_pow, nsmul_eq_mul]
    have pos : (1 : ℤ) ≤ WithZero.log (v (f x)) := xg
    have le := mul_le_mul_of_nonneg_left pos (Int.natCast_nonneg m)
    omega
  have equation : v (f y) ^ m = v (p : F) * v (f x) ^ m := by
    rw [← map_pow, ← map_pow, hy, map_add, map_one, map_mul, map_natCast, map_pow,
      v.map_add_eq_of_lt_right high, map_mul, map_pow]
  have logEq := congrArg WithZero.log equation
  rw [WithZero.log_pow, WithZero.log_mul pn (pow_ne_zero m xn), WithZero.log_pow,
    nsmul_eq_mul, nsmul_eq_mul] at logEq
  have divides : (m : ℤ) ∣ WithZero.log (v (p : F)) := by
    refine ⟨WithZero.log (v (f y)) - WithZero.log (v (f x)), ?_⟩
    rw [mul_sub, logEq, add_sub_cancel_right]
  have impossible := Int.natAbs_le_of_dvd_ne_zero divides pg.ne
  omega

include hp in
/-- Agreement on ordinary integers gives agreement modulo every power
of p, and the valued field separates the two images. -/
theorem padicMapUnique (f g : ℚ_[p] →+* F) : f = g := by
  apply IsFractionRing.ringHom_ext (A := ℤ_[p])
  intro x
  let i := algebraMap ℤ_[p] ℚ_[p]
  suffices f.comp i x = g.comp i x from this
  by_contra diff
  have nz := v.ne_zero_iff.mpr (sub_ne_zero.mpr diff)
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt nz
  have pn : v (p : F) ≠ 0 :=
    v.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have pg : WithZero.log (v (p : F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp pn).mpr hp
  have step : v (p : F) ≤ WithZero.exp (-1 : ℤ) :=
    (WithZero.log_le_iff_le_exp pn).mp (by omega)
  have pw : v (p : F) ^ n ≤ WithZero.exp (-(n : ℤ)) := by
    refine (pow_le_pow_left₀ zero_le step n).trans ?_
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
  have small (h : ℤ_[p] →+* F) :
      v (h x - (x.appr n : F)) ≤ v (p : F) ^ n := by
    rw [← map_natCast h, ← map_sub, hu, map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right zero_le (padicIntegral v hp h u)
  have bound := v.map_sub_le (small (f.comp i)) (small (g.comp i))
  rw [sub_sub_sub_cancel_right] at bound
  exact hn.not_ge (bound.trans pw)

end Integral

#print axioms padicMapUnique
end NewProof.Selmer.Number
