module

public import IntegralMonomialTaylor
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries NNReal Filter

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

private theorem degree_le_one_cases {σ : Type*} (d : σ →₀ ℕ) (hd : d.degree ≤ 1) :
    d = 0 ∨ ∃ i, d = Finsupp.single i 1 := by
  classical
  by_cases h0 : d.degree = 0
  · exact Or.inl ((Finsupp.degree_eq_zero_iff d).mp h0)
  · have hd' : d.degree = 1 := by omega
    have hcard : d.toMultiset.card = 1 :=
      (Finsupp.card_toMultiset d).trans hd'
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
    exact Or.inr ⟨i, (Finsupp.toMultiset_eq_iff.mp hi).trans (Multiset.toFinsupp_singleton i)⟩

section Algebra

variable {σ R : Type*} [CommRing R]

/-- The degree-one homogeneous part of a formal series in finitely many variables. -/
def formalLinearPart [Fintype σ] (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  ∑ i : σ, monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) f)

def formalNonlinearPart [Fintype σ] (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  f - C (constantCoeff f) - formalLinearPart f

theorem coeff_formalNonlinearPart [Fintype σ] (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (formalNonlinearPart f) = if 2 ≤ d.degree then coeff d f else 0 := by
  classical
  by_cases hd : 2 ≤ d.degree
  · have hd0 : d ≠ 0 := by intro h; subst d; simp at hd
    have hdi (i : σ) : d ≠ Finsupp.single i 1 := by intro h; rw [h, Finsupp.degree_single] at hd; omega
    simp [formalNonlinearPart, formalLinearPart, hd, coeff_C, hd0, coeff_monomial, hdi]
  · have hcase : d.degree ≤ 1 := by omega
    rcases degree_le_one_cases d hcase with rfl | ⟨i, rfl⟩
    · have hterm (j : σ) : coeff 0
          (monomial (Finsupp.single j 1) (coeff (Finsupp.single j 1) f)) = 0 := by
        rw [coeff_monomial, if_neg]
        exact Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hsum : coeff 0 (formalLinearPart f) = 0 := by
        simp [formalLinearPart, hterm]
      rw [coeff_zero_eq_constantCoeff_apply] at hsum
      simp [formalNonlinearPart, hsum, coeff_zero_eq_constantCoeff_apply]
    · simp [formalNonlinearPart, formalLinearPart, coeff_C, coeff_monomial,
        Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)]

end Algebra

section Norms

variable {σ R S : Type*} [CommRing R] [NormedCommRing S] [NormOneClass S] [IsUltrametricDist S]
variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
variable [CompleteSpace S] [IsLinearTopology S S]
variable (ι : R →+* S) (cι : Continuous ι)

include cι in
theorem eval_integral_lipschitz_of_ultrametric (f : MvPowerSeries σ R)
    (hint : ∀ d, ‖ι (coeff d f)‖ ≤ 1)
    (x y : σ → S) (hxEval : HasEval x) (hyEval : HasEval y)
    (D : ℝ) (hD : 0 ≤ D) (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖eval₂ ι x f - eval₂ ι y f‖ ≤ D := by
  let summand (z : σ → S) (d : σ →₀ ℕ) := ι (coeff d f) * d.prod fun i n => z i ^ n
  have hsum : HasSum (fun d => summand x d - summand y d) (eval₂ ι x f - eval₂ ι y f) :=
    (hasSum_eval₂ cι hxEval f).sub (hasSum_eval₂ cι hyEval f)
  apply norm_hasSum_le_bound_of_ultrametric _ _ hsum D hD
  intro d
  change ‖ι (coeff d f) * d.prod (fun i n => x i ^ n) -
    ι (coeff d f) * d.prod (fun i n => y i ^ n)‖ ≤ D
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul (hint d) ?_ (norm_nonneg _) zero_le_one).trans_eq
    (one_mul D))
  simpa only [one_pow, one_mul] using
    norm_monomial_sub_le_of_ultrametric d x y 1 D zero_le_one hD hx hy hxy

include cι in
/-- The difference of the nonlinear terms has the extra factor of
the polydisc radius. -/
theorem eval_integral_taylor_at_zero [Fintype σ] (f : MvPowerSeries σ R)
    (hint : ∀ d, ‖ι (coeff d f)‖ ≤ 1)
    (x y : σ → S) (hxEval : HasEval x) (hyEval : HasEval y)
    (r D : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hD : 0 ≤ D)
    (hx : ∀ i, ‖x i‖ ≤ r) (hy : ∀ i, ‖y i‖ ≤ r)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖eval₂ ι x f - eval₂ ι y f -
      ∑ i : σ, ι (coeff (Finsupp.single i 1) f) * (x i - y i)‖ ≤ r * D := by
  classical
  let g := formalNonlinearPart f
  have hcalc (z : σ → S) (hz : HasEval z) :
      eval₂ ι z g =
        eval₂ ι z f - ι (constantCoeff f) -
          ∑ i : σ, ι (coeff (Finsupp.single i 1) f) * z i := by
    let E := eval₂Hom cι hz
    have hM (i : σ) :
        E (monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) f)) =
          ι (coeff (Finsupp.single i 1) f) * z i := by
      change eval₂Hom cι hz (monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) f)) = _
      rw [coe_eval₂Hom, ← MvPolynomial.coe_monomial, eval₂_coe, MvPolynomial.eval₂_monomial,
        Finsupp.prod_single_index]
      · rw [pow_one]
      · exact pow_zero _
    have hC : E (C (constantCoeff f)) = ι (constantCoeff f) := by
      change eval₂Hom cι hz (C (constantCoeff f)) = _
      rw [coe_eval₂Hom, eval₂_C]
    change eval₂ ι z g = _
    rw [← coe_eval₂Hom cι hz]
    change E (f - C (constantCoeff f) -
      ∑ i : σ, monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) f)) = _
    rw [map_sub, map_sub, hC, map_sum]
    simp only [hM, E, coe_eval₂Hom]
  have hdiff :
      eval₂ ι x f - eval₂ ι y f -
        ∑ i : σ, ι (coeff (Finsupp.single i 1) f) * (x i - y i) =
      eval₂ ι x g - eval₂ ι y g := by
    rw [hcalc x hxEval, hcalc y hyEval]
    simp only [mul_sub, Finset.sum_sub_distrib]
    abel
  rw [hdiff]
  let summand (z : σ → S) (d : σ →₀ ℕ) := ι (coeff d g) * d.prod fun i n => z i ^ n
  have hsum : HasSum (fun d => summand x d - summand y d) (eval₂ ι x g - eval₂ ι y g) :=
    (hasSum_eval₂ cι hxEval g).sub (hasSum_eval₂ cι hyEval g)
  apply norm_hasSum_le_bound_of_ultrametric _ _ hsum (r * D) (mul_nonneg hr hD)
  intro d
  change ‖ι (coeff d g) * d.prod (fun i n => x i ^ n) -
    ι (coeff d g) * d.prod (fun i n => y i ^ n)‖ ≤ r * D
  rw [show g = formalNonlinearPart f from rfl, coeff_formalNonlinearPart]
  split_ifs with hd
  · rw [← mul_sub]
    refine (norm_mul_le _ _).trans ((mul_le_mul (hint d) ?_ (norm_nonneg _) zero_le_one).trans_eq
      (one_mul (r * D)))
    apply (norm_monomial_sub_le_of_ultrametric d x y r D hr hD hx hy hxy).trans
    apply mul_le_mul_of_nonneg_right _ hD
    have hk : 1 ≤ d.degree - 1 := by omega
    exact (pow_le_pow_of_le_one hr hr1 hk).trans_eq (pow_one r)
  · simp [mul_nonneg hr hD]

end Norms

#print axioms coeff_formalNonlinearPart
#print axioms eval_integral_lipschitz_of_ultrametric
#print axioms eval_integral_taylor_at_zero

end LiftingCharZero.PadicFixedDeterminant
