module

public import UltrametricIntegralRing433
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.AdicCompletion.Topology

@[expose] public section


noncomputable section

open scoped NNReal Topology WithZero
open IsDedekindDomain.HeightOneSpectrum Filter

namespace LiftingCharZero.PadicFixedDeterminant

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Annotate the field with the selected coefficient DVR. -/
def DvrFractionCarrier433 (_R K : Type*) := K

local notation "Kᵥ" => DvrFractionCarrier433 R K
local notation "P" => IsDiscreteValuationRing.maximalIdeal R

local instance : Field Kᵥ := ‹Field K›
local instance : Algebra R Kᵥ := ‹Algebra R K›
local instance : IsFractionRing R Kᵥ := ‹IsFractionRing R K›

local instance dvrAdicValued433 : Valued Kᵥ ℤᵐ⁰ := (P).adicValued (K := Kᵥ)
local instance dvrAdicRankOne433 : (Valued.v : Valuation Kᵥ ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne ((P).valuation Kᵥ) (show (1 : ℝ≥0) < 2 by norm_num)

/-- The DVR's maximal-ideal-adic norm on its given fraction field, preserving
the given field structure. -/
@[instance_reducible]
def dvrFractionNorm433 : NontriviallyNormedField Kᵥ :=
  Valued.toNontriviallyNormedField Kᵥ ℤᵐ⁰

local instance : NontriviallyNormedField Kᵥ := dvrFractionNorm433 R K

/-- Balls for the adic norm satisfy the ultrametric triangle inequality. -/
theorem dvrFraction_isUltrametric433 : IsUltrametricDist Kᵥ := by
  open scoped Valued in
  infer_instance

local instance : IsUltrametricDist Kᵥ := dvrFraction_isUltrametric433 R K

local notation "O" => ultrametricIntegralRing433 Kᵥ

private theorem norm_le_one_iff_dvrValuation433 (x : Kᵥ) :
    ‖x‖ ≤ 1 ↔ (P).valuation Kᵥ x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff (Γ₀ := ℤᵐ⁰)

/-- The actual DVR embeds into the fraction field as its closed unit ball. -/
def dvrFraction_unitBallEquiv433 : R ≃+* O := by
  let g : R →+* O := (algebraMap R Kᵥ).codRestrict O fun r =>
    (norm_le_one_iff_dvrValuation433 R K _).mpr ((P).valuation_le_one r)
  apply RingEquiv.ofBijective g
  constructor
  · intro x y hxy
    exact IsFractionRing.injective R Kᵥ (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨x, hx⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      ((norm_le_one_iff_dvrValuation433 R K (y : Kᵥ)).mp y.2)
    exact ⟨x, Subtype.ext hx⟩

@[simp] theorem dvrFraction_unitBallEquiv_coe433 (r : R) :
    (dvrFraction_unitBallEquiv433 R K r : Kᵥ) = algebraMap R Kᵥ r := rfl

lemma dvrFraction_norm_pow_iff433 {π : R} (hπ : Irreducible π) (r : R) (n : ℕ) :
    ‖algebraMap R Kᵥ r‖ ≤ ‖algebraMap R Kᵥ π‖ ^ n ↔ r ∈ (P).asIdeal ^ n := by
  have hπv : (P).valuation Kᵥ (algebraMap R Kᵥ π) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_of_algebraMap]
    exact (P).intValuation_singleton hπ.ne_zero hπ.maximalIdeal_eq
  rw [← norm_pow, Valued.toNormedField.norm_le_iff (Γ₀ := ℤᵐ⁰),
    show (Valued.v : Valuation Kᵥ ℤᵐ⁰) = (P).valuation Kᵥ from rfl,
    map_pow, hπv, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one,
    valuation_of_algebraMap, intValuation_le_pow_iff_mem]

theorem dvrFraction_norm_uniformizer_lt_one433 {π : R} (hπ : Irreducible π) :
    ‖algebraMap R Kᵥ π‖ < 1 := by
  rw [Valued.toNormedField.norm_lt_one_iff (Γ₀ := ℤᵐ⁰)]
  change (P).valuation Kᵥ (algebraMap R Kᵥ π) < 1
  apply ((P).valuation_lt_one_iff_mem π).mpr
  change π ∈ IsLocalRing.maximalIdeal R
  rw [hπ.maximalIdeal_eq]
  exact Ideal.mem_span_singleton_self π

/-- In the actual closed unit ball, the topology induced by the fraction
field's adic norm is the topology defined by the maximal-ideal powers. -/
theorem dvrFraction_unitBall_isAdic433 :
    IsAdic ((P).asIdeal.map (dvrFraction_unitBallEquiv433 R K)) := by
  let e := dvrFraction_unitBallEquiv433 R K
  let I : Ideal O := (P).asIdeal.map e
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let ρ : ℝ := ‖algebraMap R Kᵥ π‖
  have hρp : 0 < ρ := norm_pos_iff.mpr (by
    simpa only [map_zero] using (IsFractionRing.injective R Kᵥ).ne hπ.ne_zero)
  have hρ : ρ < 1 := dvrFraction_norm_uniformizer_lt_one433 R K hπ
  have hballs (n : ℕ) : ((I ^ n : Ideal O) : Set O) = Metric.closedBall (0 : O) (ρ ^ n) := by
    ext y
    obtain ⟨r, rfl⟩ := e.surjective y
    have hm : e r ∈ I ^ n ↔ r ∈ (P).asIdeal ^ n := by
      rw [show (I : Ideal O) = Ideal.map (e : R →+* O) (P).asIdeal from rfl, ← Ideal.map_pow]
      constructor
      · intro h
        obtain ⟨a, ha, h⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
        exact e.injective h ▸ ha
      · exact fun h => Ideal.mem_map_of_mem _ h
    change e r ∈ I ^ n ↔ dist (e r) 0 ≤ ρ ^ n
    rw [hm, dist_eq_norm, sub_zero]
    change r ∈ (P).asIdeal ^ n ↔ ‖(e r : Kᵥ)‖ ≤ ρ ^ n
    exact (dvrFraction_norm_pow_iff433 R K hπ r n).symm
  change IsAdic I
  rw [isAdic_iff]
  constructor
  · intro n
    rw [hballs]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ hρp.ne')
  · intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.mp hs
    have ht : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hρp.le hρ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
    have hsmall := hN N le_rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (pow_pos hρp _)] at hsmall
    refine ⟨N, ?_⟩
    rw [hballs]
    exact (Metric.closedBall_subset_ball hsmall).trans hεs

/-- The actual embedding of a DVR into its fraction field's closed unit
ball is continuous for the maximal-ideal-adic topology on the domain. -/
theorem dvrFraction_unitBall_continuous433 [TopologicalSpace R] [IsTopologicalRing R]
    (hR : IsAdic (P).asIdeal) : Continuous (dvrFraction_unitBallEquiv433 R K) := by
  let e := dvrFraction_unitBallEquiv433 R K
  apply continuous_of_continuousAt_zero e.toRingHom.toAddMonoidHom
  change Tendsto e (𝓝 0) (𝓝 (e 0))
  rw [map_zero, hR.hasBasis_nhds_zero.tendsto_iff (dvrFraction_unitBall_isAdic433 R K).hasBasis_nhds_zero]
  refine fun n _ => ⟨n, trivial, fun r hr => ?_⟩
  change e r ∈ ((P).asIdeal.map e) ^ n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hr

/-- Adic completeness of the actual DVR gives completeness of the norm
on its given fraction field. -/
theorem dvrFraction_complete433 (hR : IsAdicComplete (P).asIdeal R) : CompleteSpace Kᵥ := by
  let e := dvrFraction_unitBallEquiv433 R K
  let I : Ideal O := (P).asIdeal.map e
  have hadic : IsAdic I := dvrFraction_unitBall_isAdic433 R K
  have hO : IsAdicComplete I O := (IsAdicComplete.congr_ringEquiv (P).asIdeal e).mpr hR
  have hCO : CompleteSpace O := (hadic.isAdicComplete_iff.mp hO).1
  apply NormedField.completeSpace_iff_isComplete_closedBall.mpr
  have hb : (O : Set Kᵥ) = Metric.closedBall 0 1 := by
    ext x
    change ‖x‖ ≤ 1 ↔ dist x 0 ≤ 1
    rw [dist_zero_right]
  rw [← hb]
  exact completeSpace_coe_iff_isComplete.mp hCO

#print axioms dvrFractionNorm433
#print axioms dvrFraction_isUltrametric433
#print axioms dvrFraction_unitBallEquiv433
#print axioms dvrFraction_unitBallEquiv_coe433
#print axioms dvrFraction_norm_pow_iff433
#print axioms dvrFraction_norm_uniformizer_lt_one433
#print axioms dvrFraction_unitBall_isAdic433
#print axioms dvrFraction_unitBall_continuous433
#print axioms dvrFraction_complete433

end LiftingCharZero.PadicFixedDeterminant
