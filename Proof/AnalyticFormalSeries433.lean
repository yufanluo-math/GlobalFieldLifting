module

public import Mathlib

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology NNReal ENNReal Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 230000

variable {K σ : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [Fintype σ]

omit [CompleteSpace K] in
private lemma norm_finset_sum_le_of_ultrametric {I : Type*} (s : Finset I) (f : I → K)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private def wordVariable (d : σ →₀ ℕ) (i : Fin d.degree) : σ :=
  let l := d.toMultiset.toList
  l.get (Fin.cast (by rw [Multiset.length_toList, Finsupp.card_toMultiset]; rfl) i)

omit [IsUltrametricDist K] [CompleteSpace K] [Fintype σ] in
private theorem prod_wordVariable (d : σ →₀ ℕ) (x : σ → K) :
    (∏ i : Fin d.degree, x (wordVariable d i)) = d.prod (fun i n => x i ^ n) := by
  let l := d.toMultiset.toList
  have h : d.degree = l.length := by rw [show l = d.toMultiset.toList from rfl,
    Multiset.length_toList, Finsupp.card_toMultiset]; rfl
  calc
    (∏ i : Fin d.degree, x (wordVariable d i)) =
        ∏ i : Fin l.length, x (l.get i) :=
      Fintype.prod_equiv (finCongr h) _ _ (fun i => rfl)
    _ = (l.map x).prod := Fin.prod_univ_fun_getElem _ _
    _ = (d.toMultiset.map x).prod := by
      change (((l.map x : List K) : Multiset K).prod) = _
      rw [← Multiset.map_coe]
      exact congrArg (fun m : Multiset σ => (m.map x).prod) d.toMultiset.coe_toList
    _ = d.prod (fun i n => x i ^ n) := by
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
      exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)

private def degreePiece (n : ℕ) := {d : σ →₀ ℕ // d.degree = n}

private noncomputable instance degreePieceFintype (n : ℕ) : Fintype (degreePiece (σ := σ) n) := by
  classical
  exact Set.Finite.fintype ((Finsupp.finite_of_degree_le (σ := σ) n).subset
    (fun d hd => show d.degree ≤ n from hd.le))

private def homogeneousAnalyticSeries (f : MvPowerSeries σ K) :
    FormalMultilinearSeries K (σ → K) K :=
  fun n => ∑ d : degreePiece (σ := σ) n,
    (ContinuousMultilinearMap.mkPiRing K (Fin n) (coeff d.1 f)).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj (wordVariable d.1 (Fin.cast d.2.symm i)))

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem homogeneousAnalyticSeries_apply_diagonal (f : MvPowerSeries σ K)
    (n : ℕ) (x : σ → K) :
    homogeneousAnalyticSeries f n (fun _ => x) =
      ∑ d : degreePiece (σ := σ) n, coeff d.1 f * d.1.prod (fun i e => x i ^ e) := by
  simp only [homogeneousAnalyticSeries, sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨d, rfl⟩ _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  simp only [ContinuousLinearMap.proj_apply, Fin.cast_eq_self]
  rw [prod_wordVariable, smul_eq_mul, mul_comm]

omit [CompleteSpace K] in
private theorem norm_homogeneousAnalyticSeries_le_one (f : MvPowerSeries σ K)
    (h : ∀ d, ‖coeff d f‖ ≤ 1) (n : ℕ) :
    ‖homogeneousAnalyticSeries f n‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro x
  simp only [one_mul, homogeneousAnalyticSeries, sum_apply]
  apply norm_finset_sum_le_of_ultrametric _ _ _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  intro d _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, norm_mul]
  simp only [ContinuousLinearMap.proj_apply, norm_prod]
  exact (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
    norm_le_pi_norm (x i) _)) (h d.1) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- Evaluation in the field by the actual sum of the formal coefficients.
The subsequent convergence theorem applies on the open unit polydisc. -/
def fieldFormalEvaluation (f : MvPowerSeries σ K) (x : σ → K) : K :=
  ∑' d : σ →₀ ℕ, coeff d f * d.prod (fun j n => x j ^ n)

private theorem summable_formal_monomials (f : MvPowerSeries σ K)
    (h : ∀ d, ‖coeff d f‖ ≤ 1) {x : σ → K} (hx : ‖x‖ < 1) :
    Summable (fun d : σ →₀ ℕ => coeff d f * d.prod (fun j n => x j ^ n)) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdeg : Tendsto (Finsupp.degree : (σ →₀ ℕ) → ℕ) cofinite atTop := by
    refine tendsto_atTop.mpr (fun n => ?_)
    rw [Filter.eventually_cofinite]
    simpa only [not_le] using Finsupp.finite_of_degree_lt (σ := σ) n
  have hpow : Tendsto (fun n : ℕ => ‖x‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx
  apply tendsto_const_nhds.squeeze (hpow.comp hdeg) (fun _ => norm_nonneg _)
  intro d
  change ‖coeff d f * d.prod (fun i n => x i ^ n)‖ ≤ ‖x‖ ^ d.degree
  rw [norm_mul, Finsupp.prod, norm_prod]
  have hprod : (∏ i ∈ d.support, ‖x i ^ d i‖) ≤ ∏ i ∈ d.support, ‖x‖ ^ d i := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    gcongr
    exact norm_le_pi_norm x i
  refine (mul_le_mul (h d) hprod (by positivity) zero_le_one).trans_eq ?_
  rw [one_mul, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem fieldFormalEvaluation_hasFPowerSeries (f : MvPowerSeries σ K)
    (h : ∀ d, ‖coeff d f‖ ≤ 1) :
    HasFPowerSeriesOnBall (fieldFormalEvaluation f) (homogeneousAnalyticSeries f) 0 1 := by
  let P := homogeneousAnalyticSeries f
  have hr : (1 : ℝ≥0∞) ≤ P.radius := by
    refine P.le_radius_of_bound (r := 1) 1 ?_
    simpa using norm_homogeneousAnalyticSeries_le_one f h
  have H : HasFPowerSeriesOnBall (fieldFormalEvaluation f) P 0 1 := by
    refine ⟨hr, by simp, ?_⟩
    intro x hx
    have hn : ‖x‖ₑ < 1 := by simpa [Metric.mem_eball, edist_zero_right] using hx
    have hx' : ‖x‖ < 1 := by
      simpa using (ENNReal.toReal_lt_toReal (by finiteness : ‖x‖ₑ ≠ ⊤) (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mpr hn
    have hsum := (summable_formal_monomials f h hx').hasSum.tsum_fiberwise Finsupp.degree
    simp only [zero_add, P, homogeneousAnalyticSeries_apply_diagonal]
    convert hsum using 1
    · funext n
      change (∑ d : degreePiece (σ := σ) n, coeff d.1 f * d.1.prod (fun j e => x j ^ e)) =
        ∑' d : degreePiece (σ := σ) n, coeff d.1 f * d.1.prod (fun j e => x j ^ e)
      rw [tsum_fintype]
    · rfl
  exact H

/-- Evaluation of an actual multivariate formal power series with integral
coefficients has an analytic expansion on the whole open unit polydisc
over a complete nonarchimedean field. -/
theorem analyticOnNhd_eval_actual_integral_powerSeries (f : MvPowerSeries σ K)
    (h : ∀ d, ‖coeff d f‖ ≤ 1) :
    AnalyticOnNhd K (fieldFormalEvaluation f) (Metric.eball 0 1) :=
  (fieldFormalEvaluation_hasFPowerSeries f h).analyticOnNhd

omit [Fintype σ] in
private theorem degree_one_nat_iff (d : σ →₀ ℕ) :
    d.degree = 1 ↔ ∃ i, d = Finsupp.single i 1 := by
  classical
  constructor
  · intro hd
    have hc : d.toMultiset.card = 1 :=
      (Finsupp.card_toMultiset d).trans hd
    obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hc
    exact ⟨i, (Finsupp.toMultiset_eq_iff.mp hi).trans (Multiset.toFinsupp_singleton i)⟩
  · rintro ⟨i, rfl⟩
    exact Finsupp.degree_single i 1

/-- The derivative at the origin of the actual analytic evaluation is
its degree-one coefficient as a linear function of the increments. -/
theorem fderiv_fieldFormalEvaluation_zero (f : MvPowerSeries σ K)
    (h : ∀ d, ‖coeff d f‖ ≤ 1) (x : σ → K) :
    fderiv K (fieldFormalEvaluation f) 0 x =
      ∑ i : σ, coeff (Finsupp.single i 1) f * x i := by
  classical
  rw [(fieldFormalEvaluation_hasFPowerSeries f h).hasFPowerSeriesAt.hasFDerivAt.fderiv]
  change homogeneousAnalyticSeries f 1 (fun _ => x) = _
  rw [homogeneousAnalyticSeries_apply_diagonal]
  let j (i : σ) : degreePiece (σ := σ) 1 := ⟨Finsupp.single i 1, Finsupp.degree_single i 1⟩
  have hinj : Function.Injective j := fun _ _ h =>
    Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0) |>.mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective j := by
    rintro ⟨d, hd⟩
    obtain ⟨i, rfl⟩ := (degree_one_nat_iff d).mp hd
    exact ⟨i, rfl⟩
  refine (Fintype.sum_equiv (Equiv.ofBijective j ⟨hinj, hsurj⟩) _ _ (fun i => ?_)).symm
  change coeff (Finsupp.single i 1) f * x i =
    coeff (Finsupp.single i 1) f * (Finsupp.single i 1).prod (fun j e => x j ^ e)
  rw [Finsupp.prod_single_index (h := fun j (m : ℕ) => x j ^ m) (pow_zero (x i)), pow_one]

omit [CompleteSpace K] [Fintype σ] in
/-- The analytic evaluation agrees with genuine Mathlib formal evaluation
in the integral coefficient ring followed by the field map. -/
theorem fieldFormalEvaluation_agrees_with_integral_eval {R : Type*} [CommRing R]
    [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    [IsLinearTopology R R] [IsLinearTopology Rᵐᵒᵖ R]
    (i : R →+* K) (ci : Continuous i) (a : σ → R) (ha : HasEval a)
    (f : MvPowerSeries σ R) :
    i (eval₂ (RingHom.id R) a f) =
      fieldFormalEvaluation (MvPowerSeries.map i f) (fun j => i (a j)) := by
  have h := (hasSum_eval₂ (φ := RingHom.id R) continuous_id ha f).map i ci
  unfold fieldFormalEvaluation
  rw [← h.tsum_eq]
  congr 1
  funext d
  simp only [Function.comp_apply, coeff_map, RingHom.id_apply, map_mul, Finsupp.prod, map_prod, map_pow]

#print axioms analyticOnNhd_eval_actual_integral_powerSeries
#print axioms fderiv_fieldFormalEvaluation_zero
#print axioms fieldFormalEvaluation_agrees_with_integral_eval

end LiftingCharZero.PadicFixedDeterminant
