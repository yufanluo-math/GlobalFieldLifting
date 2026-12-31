module
public import Mathlib

public import AdicPrimeNorm
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Topology.Algebra.Valued.NormedValued

@[expose] public section


noncomputable section

open IsDedekindDomain WithZero Multiplicative
open scoped NNReal Pointwise Valued

namespace LiftingAudit.SpectralAdicProlongation

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F

private instance completion_isRankOneDiscrete :
    (Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete := by
  have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' (v.valuation K)
  exact ⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup, HeightOneSpectrum.adicCompletion_valueGroup_eq K v],
    h.generator_lt_one⟩

local instance : (Valued.v : Valuation F ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne (Valued.v : Valuation F ℤᵐ⁰)
    (e := (2 : ℝ≥0)) (by norm_num)

/-- The spectral valuation on the separable closure of the actual
    adic completion at a nonzero prime. -/
def closureValuation : Valuation Ω ℝ≥0 where
  toFun x := ⟨spectralNorm F Ω x, spectralNorm_nonneg x⟩
  map_zero' := NNReal.eq spectralNorm_zero
  map_one' := NNReal.eq spectralNorm_one
  map_mul' x y := NNReal.eq (spectralAlgNorm_mul x y)
  map_add_le_max' x y := isNonarchimedean_spectralNorm x y

/-- The spectral valuation extends exactly the prescribed valuation
    ring on the completion. -/
theorem comap_closureValuation :
    (closureValuation K v).valuationSubring.comap (algebraMap F Ω) =
      v.adicCompletionIntegers K := by
  ext x
  rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
  change spectralNorm F Ω (algebraMap F Ω x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [spectralNorm_extends]
  exact Valued.toNormedField.norm_le_one_iff

/-- Every member of the actual absolute local Galois group preserves
    this prolongation. -/
theorem mem_decomposition (g : Gal(Ω/F)) :
    g ∈ (closureValuation K v).valuationSubring.decompositionSubgroup F := by
  change g • (closureValuation K v).valuationSubring =
    (closureValuation K v).valuationSubring
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change spectralNorm F Ω (g⁻¹ x) ≤ 1 ↔ spectralNorm F Ω x ≤ 1
  rw [← spectralNorm_eq_of_equiv g⁻¹ x]

/-- The entire absolute local group acts on the spectral valuation
    ring, via the actual decomposition subgroup. -/
def toDecomposition :
    Gal(Ω/F) →* (closureValuation K v).valuationSubring.decompositionSubgroup F where
  toFun g := ⟨g, mem_decomposition K v g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

#print axioms closureValuation
#print axioms comap_closureValuation
#print axioms mem_decomposition
#print axioms toDecomposition

end LiftingAudit.SpectralAdicProlongation
