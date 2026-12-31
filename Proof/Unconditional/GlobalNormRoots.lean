module

public import Mathlib

@[expose] public section


/-!
# A finite product over roots of unity

Rotation of the variable shows that the product of the m linear
factors only involves powers divisible by m. Evaluation at 0 and 1
determines the two possible coefficients. Evaluation in arbitrary
commutative algebras will let us truncate the calculation.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open Polynomial Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {B : Type} [Field B]

theorem coeff_rotate (z : B) (P : B[X]) (n : ℕ) :
    (compRingHom (C z * X) P).coeff n = P.coeff n * z^n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq,add_mul]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    change ((C a * X^i).comp (C z * X)).coeff n = _
    rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,← mul_assoc,← map_mul,
      C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial,coeff_monomial,coeff_monomial]
    by_cases he : i = n
    · subst n
      simp
    · simp [he]

def factors (m : ℕ) (z : B) : B[X] := ∏ i ∈ range m, (1 - C (z^i) * X)

variable {m : ℕ} [NeZero m] {z : B} (hz : IsPrimitiveRoot z m)

omit [NeZero m] in
include hz in
theorem factors_rotate : compRingHom (C z * X) (factors m z) = factors m z := by
  have step (i : ℕ) : compRingHom (C z * X) (1 - C (z^i) * X) = 1 - C (z^(i+1)) * X := by
    change (1 - C (z^i) * X).comp (C z * X) = _
    rw [sub_comp,one_comp,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,pow_succ]
  unfold factors
  rw [map_prod]
  simp only [step]
  have e := Finset.prod_range_succ' (fun i => (1 : B[X]) - C (z^i) * X) m
  rw [Finset.prod_range_succ,hz.pow_eq_one,pow_zero] at e
  exact mul_right_cancel₀ (show (1 : B[X]) - C 1 * X ≠ 0 from fun h => by
    have q := congrArg (Polynomial.eval 0) h
    simp at q) e.symm

include hz in
theorem factors_formula : factors m z = 1 - X^m := by
  let P := factors m z
  have hp : 0 < m := NeZero.pos _
  have deg : P.natDegree ≤ m := by
    refine (natDegree_prod_le _ _).trans ?_
    have b (i : ℕ) (_ : i ∈ range m) : ((1 : B[X]) - C (z^i) * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans natDegree_X.le))
    exact (Finset.sum_le_sum b).trans (by simp)
  have c0 : P.coeff 0 = 1 := by simp [P,factors,coeff_zero_prod]
  have ci (i : ℕ) (hi : 0 < i) (im : i < m) : P.coeff i = 0 := by
    have e := congrArg (fun Q : B[X] => Q.coeff i) (factors_rotate hz)
    change (compRingHom (C z * X) P).coeff i = P.coeff i at e
    rw [coeff_rotate] at e
    by_contra hn
    exact (IsPrimitiveRoot.iff hp).mp hz |>.2 i hi im (mul_left_cancel₀ hn (e.trans (mul_one _).symm))
  have form : P = 1 + C (P.coeff m) * X^m := by
    ext i
    rw [coeff_add,coeff_one,C_mul_X_pow_eq_monomial,coeff_monomial]
    rcases Nat.eq_zero_or_pos i with rfl|hi
    · simp [c0,hp.ne']
    rcases lt_trichotomy i m with lt|eq|gt
    · simp [ci i hi lt,hi.ne',lt.ne']
    · simp [eq,hp.ne']
    · simp [coeff_eq_zero_of_natDegree_lt (deg.trans_lt gt),hi.ne',gt.ne]
  have at1 : P.eval 1 = 0 := by
    unfold P factors
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hp) (by simp)
  rw [form,eval_add,eval_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] at at1
  have c : P.coeff m = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  change P = _
  rw [form,c,map_neg,map_one,neg_mul,one_mul,sub_eq_add_neg]

variable {R : Type} [CommRing R]

include hz in
theorem product_factor (f : B →+* R) (x : R) :
    ∏ i ∈ range m, (1 - f (z^i) * x) = 1 - x^m := by
  have e := congrArg (eval₂RingHom f x) (factors_formula hz)
  unfold factors at e
  have ec : eval₂RingHom f x (C z) = f z := by change eval₂ f x (C z) = _; rw [eval₂_C]
  have ex : eval₂RingHom f x (X : B[X]) = x := by change eval₂ f x X = _; rw [eval₂_X]
  simpa only [map_prod,map_sub,map_one,map_mul,map_pow,ec,ex] using e


theorem periodic_prod (b : ℕ) (t : ℕ → R) (step : ∀ i, t (b+i) = t i) (g : ℕ) :
    ∏ i ∈ range (b*g), t i = (∏ i ∈ range b, t i)^g := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,add_comm (b*n) b,Finset.prod_range_add,pow_succ']
    simp only [step,ih]

def period (m d : ℕ) := m / Nat.gcd m d

omit [NeZero m] in
theorem period_mul (d : ℕ) : period m d * m.gcd d = m :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left m d)

theorem period_pos (d : ℕ) : 0 < period m d := by
  apply Nat.pos_of_ne_zero
  intro he
  have h := period_mul (m := m) d
  rw [he,zero_mul] at h
  exact NeZero.ne _ h.symm

include hz in
theorem power_primitive (d : ℕ) : IsPrimitiveRoot (z^d) (period m d) := by
  have hg := Nat.gcd_pos_of_pos_left d (NeZero.pos m)
  have h1 := hz.pow_of_dvd hg.ne' (Nat.gcd_dvd_left m d)
  have h2 := h1.pow_of_coprime (d / Nat.gcd m d) (Nat.coprime_div_gcd_div_gcd hg).symm
  rw [← pow_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)] at h2
  exact h2

include hz in
theorem factor_norm (f : B →+* R) (x : R) (d : ℕ) {a : B} (ha : a ^ period m d = 1) :
    ∏ i ∈ range m, (1 - f (a * (z^d)^i) * x^d) =
      (1 - x^(d * period m d)) ^ (m.gcd d) := by
  let b := period m d
  letI : NeZero b := ⟨(period_pos d).ne'⟩
  let t (i : ℕ) := 1 - f ((z^d)^i) * (f a * x^d)
  have ph : IsPrimitiveRoot (z^d) b := power_primitive hz d
  have per (i : ℕ) : t (b+i) = t i := by unfold t; rw [pow_add,ph.pow_eq_one,one_mul]
  have hp : ∏ i ∈ range m, (1 - f (a * (z^d)^i) * x^d) = ∏ i ∈ range (b * m.gcd d), t i := by
    rw [show b * m.gcd d = m from period_mul d]
    apply Finset.prod_congr rfl
    intro i _
    unfold t
    rw [map_mul,mul_comm (f a),mul_assoc]
  rw [hp,periodic_prod b t per,show ∏ i ∈ range b, t i = 1 - (f a * x^d)^b from
      product_factor ph f (f a * x^d),mul_pow,← map_pow,show a^b = 1 from ha,
      map_one,one_mul,← pow_mul]

#print axioms factor_norm
end GlobalProof.FF.Kummer.Norm
end
