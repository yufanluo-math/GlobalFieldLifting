module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section


/-! Split the exponents of a multivariate formal power series into their
quotients and remainders modulo the characteristic. Over a perfect
coefficient field this gives a finite expansion in Frobenius powers. -/

open scoped BigOperators

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {k σ : Type*} [Field k] {p : ℕ}

section Exponents

variable [Fintype σ]

private def finiteExponent433 (f : σ → ℕ) : σ →₀ ℕ := by
  classical
  exact Finsupp.onFinset Finset.univ f (fun _ _ => Finset.mem_univ _)

@[simp] private theorem finiteExponent433_apply (f : σ → ℕ) (i : σ) :
    finiteExponent433 f i = f i := rfl

/-- The monomial exponents in one remainder class modulo the characteristic. -/
def frobeniusResidueExponent433 (a : σ → Fin p) : σ →₀ ℕ :=
  finiteExponent433 (fun i => (a i).val)

@[simp] theorem frobeniusResidueExponent433_apply (a : σ → Fin p) (i : σ) :
    frobeniusResidueExponent433 a i = (a i).val := rfl

private theorem add_exponent_mod_of_dvd (a t : ℕ) (ha : a < p) (ht : p ∣ t) :
    (a + t) % p = a := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private theorem frobeniusExponent_mod (a : σ → Fin p) (n : σ →₀ ℕ) (i : σ) :
    (frobeniusResidueExponent433 a + p • n) i % p = (a i).val := by
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, frobeniusResidueExponent433_apply]
  exact add_exponent_mod_of_dvd _ _ (a i).isLt (dvd_mul_right _ _)

end Exponents

section ExpChar

variable [ExpChar k p]

private theorem coeff_frobenius_pow_smul (hp : p ≠ 0) (f : MvPowerSeries σ k)
    (n : σ →₀ ℕ) : coeff (p • n) (f ^ p) = (coeff n f) ^ p := by
  have h := congrArg (coeff (p • n)) (MvPowerSeries.map_frobenius_expand p hp (f := f)).symm
  simpa only [coeff_map, coeff_expand_smul, frobenius_def] using h

private theorem coeff_frobenius_pow_of_not_dvd (hp : p ≠ 0) (f : MvPowerSeries σ k)
    {n : σ →₀ ℕ} {i : σ} (hi : ¬ p ∣ n i) : coeff n (f ^ p) = 0 := by
  rw [← MvPowerSeries.map_frobenius_expand p hp, coeff_map,
    coeff_expand_of_not_dvd p hp f hi, map_zero]

variable [Fintype σ] [DecidableEq σ]

/-- A coefficient with a given remainder reads exactly the series in that
remainder class. Distinct remainders cannot contribute to it. -/
theorem coeff_frobeniusBlocks433 (hp : p ≠ 0) (F : (σ → Fin p) → MvPowerSeries σ k)
    (a : σ → Fin p) (n : σ →₀ ℕ) :
    coeff (frobeniusResidueExponent433 a + p • n)
      (∑ b, monomial (frobeniusResidueExponent433 b) (1 : k) * F b ^ p) =
      (coeff n (F a)) ^ p := by
  classical
  rw [map_sum, Finset.sum_eq_single a]
  · rw [coeff_add_monomial_mul, one_mul, coeff_frobenius_pow_smul hp]
  · intro b _ hba
    rw [coeff_monomial_mul]
    by_cases hle : frobeniusResidueExponent433 b ≤ frobeniusResidueExponent433 a + p • n
    · rw [if_pos hle, one_mul]
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra! hall
        exact hba (funext hall)
      apply coeff_frobenius_pow_of_not_dvd hp (i := i)
      intro hd
      have hadd : (b i).val +
          (frobeniusResidueExponent433 a + p • n - frobeniusResidueExponent433 b) i =
          (frobeniusResidueExponent433 a + p • n) i := by
        simpa only [Finsupp.add_apply, frobeniusResidueExponent433_apply] using
          congrArg (fun d : σ →₀ ℕ => d i) (add_tsub_cancel_of_le hle)
      have hmod : (frobeniusResidueExponent433 a + p • n) i % p = (b i).val := by
        rw [← hadd]
        exact add_exponent_mod_of_dvd _ _ (b i).isLt hd
      exact hi (Fin.ext (hmod.symm.trans (frobeniusExponent_mod a n i)))
    · rw [if_neg hle]
  · simp

variable [PerfectRing k p]

/-- The power-series block whose Frobenius contributes the coefficients
in the given remainder class. -/
def formalFrobeniusBlock433 (f : MvPowerSeries σ k) (a : σ → Fin p) : MvPowerSeries σ k :=
  fun n => (frobeniusEquiv k p).symm (coeff (frobeniusResidueExponent433 a + p • n) f)

/-- The finite expansion into powers, as an equality of the original
formal series and without any convergence assumption on a derivation. -/
theorem formalFrobeniusBlock_sum433 (hp : p ≠ 0) (f : MvPowerSeries σ k) :
    (∑ a : σ → Fin p, monomial (frobeniusResidueExponent433 a) (1 : k) *
      formalFrobeniusBlock433 f a ^ p) = f := by
  classical
  apply MvPowerSeries.ext
  intro m
  let a (i : σ) : Fin p := ⟨m i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  let n : σ →₀ ℕ := finiteExponent433 (fun i => m i / p)
  have hm : frobeniusResidueExponent433 a + p • n = m := by
    ext i
    simpa only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.cast_id, frobeniusResidueExponent433_apply, finiteExponent433_apply, a, n] using
      Nat.mod_add_div (m i) p
  rw [← hm, coeff_frobeniusBlocks433 hp]
  change ((frobeniusEquiv k p).symm (coeff (frobeniusResidueExponent433 a + p • n) f)) ^ p = _
  exact frobeniusEquiv_symm_pow_p k p _

/-- The same remainder read shows uniqueness of the finite expansion. -/
theorem formalFrobeniusBlock_sum_injective433 (hp : p ≠ 0) :
    Function.Injective (fun F : (σ → Fin p) → MvPowerSeries σ k =>
      ∑ a, monomial (frobeniusResidueExponent433 a) (1 : k) * F a ^ p) := by
  intro F G h
  funext a
  apply MvPowerSeries.ext
  intro n
  have hcoeff := congrArg (fun f : MvPowerSeries σ k =>
    coeff (frobeniusResidueExponent433 a + p • n) f) h
  simp only [coeff_frobeniusBlocks433 hp] at hcoeff
  exact (frobeniusEquiv k p).injective hcoeff

end ExpChar

#print axioms coeff_frobeniusBlocks433
#print axioms formalFrobeniusBlock_sum433
#print axioms formalFrobeniusBlock_sum_injective433

end LiftingCharZero.PadicFixedDeterminant
