module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The square root in the prescribed branch, including p = 2, and its precision.
Adapted from the earlier proof project files
RegularFrobeniusPadicSqrt.lean, RegularFrobeniusRankTwo.lean, RegularFrobeniusPadicPrecision.lean. -/

section PadicSqrt
open Polynomial

namespace NewProof.Graded

/-- Hensel's lemma for the square-root branch used for the rank-two diagonal. -/
theorem padic_square_root_near_one {p : ℕ} [Fact p.Prime] (Q : ℤ_[p])
    (hQ : ‖Q - 1‖ < ‖(2 : ℤ_[p])‖ ^ 2) :
    ∃ a : ℤ_[p], a ^ 2 = Q ∧ ‖a - 1‖ < ‖(2 : ℤ_[p])‖ ∧
      (∀ b : ℤ_[p], b ^ 2 = Q → ‖b - 1‖ < ‖(2 : ℤ_[p])‖ → b = a) := by
  let F : Polynomial ℤ_[p] := X ^ 2 - C Q
  have he (a : ℤ_[p]) : F.eval a = a ^ 2 - Q := by simp [F]
  have hd : F.derivative.eval 1 = (2 : ℤ_[p]) := by simp [F, one_add_one_eq_two]
  have hF : ‖F.eval 1‖ < ‖F.derivative.eval 1‖ ^ 2 := by
    rw [he, hd, one_pow, norm_sub_rev]
    exact hQ
  obtain ⟨a, ha, hm, -, hu⟩ := hensels_lemma hF
  simp only [Polynomial.coe_aeval_eq_eval] at ha hm hu
  rw [he, sub_eq_zero] at ha
  rw [hd] at hm
  refine ⟨a, ha, hm, fun b hb hbn => hu b ?_ ?_⟩
  · simp [he, hb]
  · rwa [hd]

private theorem norm_two_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ‖(2 : ℤ_[p])‖ = 1 := by
  have hnd : ¬ (p : ℤ) ∣ (2 : ℤ) := by
    exact_mod_cast (show ¬p ∣ 2 by
      intro h
      have htwo := (Nat.dvd_prime Nat.prime_two).mp h
      exact htwo.elim (Fact.out : p.Prime).ne_one hp)
  have hn : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
    exact_mod_cast (show ¬ ‖((2 : ℤ) : ℤ_[p])‖ < 1 from
      (PadicInt.norm_int_lt_one_iff_dvd (p := p) 2).not.mpr hnd)
  exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt hn)

/-- If the norm is one modulo the cube of p, its chosen square root belongs
to 1+pℤp in odd characteristic and to 1+4ℤ2 at p=2. -/
theorem padic_square_root_branch {p : ℕ} [Fact p.Prime] {Q : ℤ_[p]}
    (hQ : ((p : ℤ_[p]) ^ 3) ∣ Q - 1) :
    ∃ a : ℤ_[p], a ^ 2 = Q ∧ IsUnit a ∧
      (if p = 2 then (4 : ℤ_[p]) ∣ a - 1 else (p : ℤ_[p]) ∣ a - 1) ∧
      (∀ b : ℤ_[p], b ^ 2 = Q →
        (if p = 2 then (4 : ℤ_[p]) ∣ b - 1 else (p : ℤ_[p]) ∣ b - 1) → b = a) := by
  have hpOne : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpnorm0 : 0 < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p]
    positivity
  have hpnorm1 : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact (inv_lt_one₀ (by positivity)).2 hpOne
  have hnorm2 : ‖(p : ℤ_[p])‖ ≤ ‖(2 : ℤ_[p])‖ := by
    by_cases hp : p = 2
    · subst p
      rfl
    · rw [norm_two_odd hp]
      exact hpnorm1.le
  have hHensel : ‖Q - 1‖ < ‖(2 : ℤ_[p])‖ ^ 2 := by
    obtain ⟨u, hu⟩ := hQ
    rw [hu, norm_mul, norm_pow]
    calc
      ‖(p : ℤ_[p])‖ ^ 3 * ‖u‖ ≤ ‖(p : ℤ_[p])‖ ^ 3 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one u)
          (pow_nonneg (norm_nonneg _) 3)
      _ < ‖(p : ℤ_[p])‖ ^ 2 := by
        rw [pow_succ]
        simpa only [mul_one] using mul_lt_mul_of_pos_left hpnorm1 (pow_pos hpnorm0 2)
      _ ≤ ‖(2 : ℤ_[p])‖ ^ 2 := by gcongr
  have hbranch (x : ℤ_[p]) : ‖x‖ < ‖(2 : ℤ_[p])‖ ↔
      (if p = 2 then (4 : ℤ_[p]) ∣ x else (p : ℤ_[p]) ∣ x) := by
    by_cases hp : p = 2
    · subst p
      simp only [ite_true]
      have hn : ‖(2 : ℤ_[2])‖ = ((2 : ℕ) : ℝ) ^ (-1 : ℤ) := by
        simpa only [Nat.cast_ofNat, pow_one, Nat.cast_one] using (PadicInt.norm_p_pow (p := 2) 1)
      rw [hn, PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (p := 2)]
      change ‖x‖ ≤ ((2 : ℕ) : ℝ) ^ (-2 : ℤ) ↔ (4 : ℤ_[2]) ∣ x
      have hneg : (-2 : ℤ) = -(↑(2 : ℕ) : ℤ) := by norm_num
      rw [hneg, PadicInt.norm_le_pow_iff_mem_span_pow x 2, Ideal.mem_span_singleton]
      norm_num
    · rw [if_neg hp, norm_two_odd hp, PadicInt.norm_lt_one_iff_dvd]
  obtain ⟨a, ha, hnear, hu⟩ := padic_square_root_near_one Q hHensel
  have hlt : ‖a - 1‖ < 1 := lt_of_lt_of_le hnear (PadicInt.norm_le_one _)
  have hunit : IsUnit a := by
    apply PadicInt.isUnit_iff.mpr
    exact PadicInt.norm_eq_of_norm_add_lt_right (z1 := a) (z2 := -1) (by simpa [sub_eq_add_neg] using hlt)
      |>.trans (by simp)
  exact ⟨a, ha, hunit, (hbranch _).mp hnear,
    fun b hb hbn => hu b hb ((hbranch _).mpr hbn)⟩

end NewProof.Graded
end PadicSqrt

section RankTwo
namespace NewProof.Graded

open IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The eigenvalue gap in the rank-two coroot matches the norm gap. -/
theorem rank_two_gap (a : Rˣ) :
    addVal R ((a : R) - ((a⁻¹ : Rˣ) : R)) = addVal R ((a : R)^2 - 1) := by
  have hunit : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun u : Rˣ => (u : R)) (mul_inv_cancel a)
  have hgap : (a : R) - ((a⁻¹ : Rˣ) : R) =
      ((a : R)^2 - 1) * ((a⁻¹ : Rˣ) : R) := by
    linear_combination (norm := ring_nf) -(a : R) * hunit
  rw [hgap, addVal_mul, addVal_eq_zero_of_unit, add_zero]

/-- Replacing the norm changes the square root with exactly the loss measured by the sum. -/
theorem rank_two_norm_change (a b : Rˣ) :
    addVal R ((b : R)^2 - (a : R)^2) =
      addVal R ((b : R) - (a : R)) + addVal R ((b : R) + (a : R)) := by
  rw [← addVal_mul]
  congr 1
  ring

/-- If two is a unit, the square roots reducing to one have a unit sum. -/
theorem rank_two_odd_branch_sum (a b : Rˣ)
    (h₂ : IsLocalRing.residue R 2 ≠ 0)
    (ha : IsLocalRing.residue R (a : R) = 1)
    (hb : IsLocalRing.residue R (b : R) = 1) :
    addVal R ((b : R) + (a : R)) = 0 := by
  have hu : IsUnit ((b : R) + (a : R)) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, ha, hb, ← map_one (IsLocalRing.residue R),
      ← map_add, one_add_one_eq_two]
    exact h₂
  rw [← hu.unit_spec]
  exact addVal_eq_zero_of_unit hu.unit

/-- In residue characteristic two the branch in (1+4R) has a sum with valuation
equal to that of two, which is precisely the loss in the norm change. -/
theorem rank_two_dyadic_branch_sum (a b : Rˣ)
    (h₂ : IsLocalRing.residue R 2 = 0) (u v : R)
    (ha : (a : R) = 1 + 4 * u) (hb : (b : R) = 1 + 4 * v) :
    addVal R ((b : R) + (a : R)) = addVal R (2 : R) := by
  have hsum : (b : R) + (a : R) = 2 * (1 + 2 * (u + v)) := by rw [ha, hb]; ring
  have hu : IsUnit (1 + 2 * (u + v)) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, map_mul, h₂, zero_mul, map_one, add_zero]
    exact one_ne_zero
  rw [hsum, addVal_mul, ← hu.unit_spec, addVal_eq_zero_of_unit, add_zero]

end NewProof.Graded
end RankTwo

section PadicPrecision
namespace NewProof.Graded

open IsDiscreteValuationRing

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The inclusion of p-adic integers scales their valuation by ramification
index e, when the image of p has valuation e. -/
theorem valuation_of_padic_image (f : ℤ_[p] →+* R) {e : ℕ} (he : 0 < e)
    (hp : addVal R (f (p : ℤ_[p])) = e) (x : ℤ_[p]) :
    addVal R (f x) = (e : ℕ∞) * addVal ℤ_[p] x := by
  by_cases hx : x = 0
  · rw [hx, map_zero, addVal_zero, addVal_zero, ENat.mul_top]
    exact_mod_cast (Nat.ne_of_gt he)
  obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hx PadicInt.irreducible_p
  have hn : addVal ℤ_[p] x = n := addVal_def _ u PadicInt.irreducible_p n hu
  let uf := Units.map f.toMonoidHom u
  have huf : f (u : ℤ_[p]) = (uf : R) := rfl
  rw [hn, hu, map_mul, map_pow, huf, addVal_mul, addVal_eq_zero_of_unit, zero_add,
    addVal_pow, hp, nsmul_eq_mul, mul_comm]

/-- Reduction of the image modulo depth (3e) suffices to apply Hensel in
the smaller ring ℤₚ. -/
theorem padic_cube_divides_of_image_depth (f : ℤ_[p] →+* R) {e : ℕ} (he : 0 < e)
    (hp : addVal R (f (p : ℤ_[p])) = e) (x : ℤ_[p])
    (hx : ↑(e * 3) ≤ addVal R (f x)) : (p : ℤ_[p]) ^ 3 ∣ x := by
  apply (addVal_le_iff_dvd).mp
  rw [PadicInt.irreducible_p.addVal_pow]
  by_contra! hbad
  have ht : addVal ℤ_[p] x ≠ ⊤ := ne_of_lt (hbad.trans_le le_top)
  let n := (addVal ℤ_[p] x).toNat
  have hn : addVal ℤ_[p] x = n := (ENat.natCast_toNat ht).symm
  rw [valuation_of_padic_image f he hp, hn, ← ENat.natCast_mul, ENat.natCast_le_natCast] at hx
  rw [hn, ENat.natCast_lt_natCast] at hbad
  exact (not_le_of_gt hbad) (Nat.le_of_mul_le_mul_left hx he)

/-- Division by the sum of two roots loses at most e digits. -/
theorem valuation_ge_of_add_le_loss {x y : ℕ∞} {m e L : ℕ}
    (hx : ↑L ≤ x + y) (hy : y ≤ ↑e) (h : m + e ≤ L) : ↑m ≤ x := by
  by_contra! hbad
  have hf : y ≠ ⊤ := by
    intro ht
    rw [ht] at hy
    exact ENat.top_ne_natCast e (eq_top_iff.mpr hy).symm
  have hxy : x + y < ↑m + y := WithTop.add_lt_add_right hf hbad
  have hstep : ↑m + y ≤ ↑(m + e) := by
    rw [ENat.natCast_add]
    exact add_le_add_right hy _
  exact (not_lt_of_ge hx) (hxy.trans_le (hstep.trans (ENat.natCast_le_natCast.mpr h)))

theorem square_root_sum_under_padic_map (f : ℤ_[p] →+* R) {e : ℕ} (he : 0 < e)
    (hp : addVal R (f (p : ℤ_[p])) = e) (a b : ℤ_[p]ˣ)
    (ha : if p = 2 then (4 : ℤ_[p]) ∣ (a : ℤ_[p]) - 1 else (p : ℤ_[p]) ∣ (a : ℤ_[p]) - 1)
    (hb : if p = 2 then (4 : ℤ_[p]) ∣ (b : ℤ_[p]) - 1 else (p : ℤ_[p]) ∣ (b : ℤ_[p]) - 1) :
    addVal R (f (b : ℤ_[p]) + f (a : ℤ_[p])) ≤ e := by
  let red := IsLocalRing.residue R
  have hzero : red (f (p : ℤ_[p])) = 0 := by
    by_contra hne
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hne
    rw [(addVal_eq_zero_iff.mpr hunit)] at hp
    exact (Nat.ne_of_gt he) (ENat.natCast_inj.mp hp.symm)
  let a' := Units.map f.toMonoidHom a
  let b' := Units.map f.toMonoidHom b
  by_cases htwo : p = 2
  · subst p
    simp only [ite_true] at ha hb
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    have ha' : (a' : R) = 1 + 4 * f u := by
      change f (a : ℤ_[2]) = _
      have ha0 : (a : ℤ_[2]) = 1 + 4 * u := by linear_combination hu
      rw [ha0, map_add, map_mul, map_one, map_ofNat]
    have hb' : (b' : R) = 1 + 4 * f v := by
      change f (b : ℤ_[2]) = _
      have hb0 : (b : ℤ_[2]) = 1 + 4 * v := by linear_combination hv
      rw [hb0, map_add, map_mul, map_one, map_ofNat]
    have h2 : red (2 : R) = 0 := by
      change red (f (2 : ℤ_[2])) = 0 at hzero
      rwa [map_ofNat] at hzero
    change addVal R ((b' : R) + (a' : R)) ≤ _
    rw [rank_two_dyadic_branch_sum a' b' h2 (f u) (f v) ha' hb']
    change addVal R (f (2 : ℤ_[2])) = e at hp
    rw [map_ofNat] at hp
    exact hp.le
  · simp only [if_neg htwo] at ha hb
    have h2Z : IsUnit (2 : ℤ_[p]) := by
      apply PadicInt.isUnit_iff.mpr
      have hnd : ¬ (p : ℤ) ∣ (2 : ℤ) := by
        exact_mod_cast (show ¬p ∣ 2 by
          intro h
          have ht := (Nat.dvd_prime Nat.prime_two).mp h
          exact ht.elim (Fact.out : p.Prime).ne_one htwo)
      have hn : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
        exact_mod_cast (show ¬ ‖((2 : ℤ) : ℤ_[p])‖ < 1 from
          (PadicInt.norm_int_lt_one_iff_dvd (p := p) 2).not.mpr hnd)
      exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt hn)
    have h2 : red (2 : R) ≠ 0 := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
      simpa only [map_ofNat] using h2Z.map f
    have hred1 (c : ℤ_[p]) (hc : (p : ℤ_[p]) ∣ c - 1) : red (f c) = 1 := by
      obtain ⟨w, hw⟩ := hc
      have hc' : c = 1 + (p : ℤ_[p]) * w := by linear_combination hw
      rw [hc']
      simp only [map_add, map_mul, map_one, hzero, zero_mul, add_zero]
    change addVal R ((b' : R) + (a' : R)) ≤ _
    rw [rank_two_odd_branch_sum a' b' h2 (hred1 _ ha) (hred1 _ hb)]
    exact zero_le

/-- The finite congruence of two norms bounds the difference between any
two square roots on their specified branches. -/
theorem padic_square_roots_precision (f : ℤ_[p] →+* R) {e : ℕ} (he : 0 < e)
    (hp : addVal R (f (p : ℤ_[p])) = e)
    {π : R} (hπ : Irreducible π) {m L : ℕ} (hm : m + e ≤ L)
    (a₀ a : ℤ_[p]ˣ)
    (hb₀ : if p = 2 then (4 : ℤ_[p]) ∣ (a₀ : ℤ_[p]) - 1 else (p : ℤ_[p]) ∣ (a₀ : ℤ_[p]) - 1)
    (hb : if p = 2 then (4 : ℤ_[p]) ∣ (a : ℤ_[p]) - 1 else (p : ℤ_[p]) ∣ (a : ℤ_[p]) - 1)
    (hprec : π ^ L ∣ f ((a : ℤ_[p]) ^ 2) - f ((a₀ : ℤ_[p]) ^ 2)) :
    π ^ m ∣ f (a : ℤ_[p]) - f (a₀ : ℤ_[p]) := by
  apply (addVal_le_iff_dvd).mp
  rw [hπ.addVal_pow]
  have hval := rank_two_norm_change (Units.map f.toMonoidHom a₀) (Units.map f.toMonoidHom a)
  change addVal R (f (a : ℤ_[p]) ^ 2 - f (a₀ : ℤ_[p]) ^ 2) =
    addVal R (f (a : ℤ_[p]) - f (a₀ : ℤ_[p])) + addVal R (f (a : ℤ_[p]) + f (a₀ : ℤ_[p])) at hval
  rw [← map_pow, ← map_pow] at hval
  have hprec' : (L : ℕ∞) ≤ addVal R (f (a : ℤ_[p]) - f (a₀ : ℤ_[p])) +
      addVal R (f (a : ℤ_[p]) + f (a₀ : ℤ_[p])) := by
    rw [← hval]
    simpa only [hπ.addVal_pow] using (addVal_le_iff_dvd).mpr hprec
  exact valuation_ge_of_add_le_loss hprec' (square_root_sum_under_padic_map f he hp a₀ a hb₀ hb) hm

end NewProof.Graded
end PadicPrecision
