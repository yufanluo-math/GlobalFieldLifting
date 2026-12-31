module

public import SpectralAdicProlongation
public import GroundTheory.GlobalFields.LocalFieldAtPlace
public import GroundTheory.LocalFields.SeparableClosure

@[expose] public section


/-! Local-field structures at arbitrary finite-residue height-one primes. -/

noncomputable section

open IsDedekindDomain IsLocalRing GroundTheory.Global WithZero Multiplicative
open scoped WithZero NNReal

namespace LiftingAudit.ActualAdicLocalField

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A) [Finite (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K

private instance completion_rankOne :
    (Valued.v : Valuation F ℤᵐ⁰).RankOne := by
  have h : (v.valuation K).IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' (v.valuation K)
  let : (Valued.v : Valuation F ℤᵐ⁰).IsRankOneDiscrete :=
    ⟨h.generator, by rw [h.generator_zpowers_eq_valueGroup,
      HeightOneSpectrum.adicCompletion_valueGroup_eq K v], h.generator_lt_one⟩
  exact Valuation.IsRankOneDiscrete.rankOne (Valued.v : Valuation F ℤᵐ⁰) (e := (2 : ℝ≥0)) (by norm_num)

/-- Finite residue suffices for compactness of the actual completed
    integers, with the existing adic topology. -/
theorem isCompact_adicCompletionIntegers : IsCompact (O : Set F) := by
  have hclosed : IsClosed (O : Set F) := (Valued.isClopen_integer F).isClosed
  have : CompleteSpace (Valued.integer F) := hclosed.completeSpace_coe
  have : IsDiscreteValuationRing (Valued.integer F) :=
    inferInstanceAs (IsDiscreteValuationRing O)
  have : Finite (Valued.ResidueField F) := inferInstanceAs (Finite (ResidueField O))
  have hcap : CompactSpace (Valued.integer F) :=
    Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.2
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isCompact_iff_compactSpace.2 hcap

/-- The actual completion is an instance of the same local-field
    interface used by the pinned tame-extension theory. -/
theorem isNonarchimedeanLocalField :
    IsNonarchimedeanLocalField F := by
  let : LocallyCompactSpace F :=
    (isCompact_adicCompletionIntegers K v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers K).zero_mem)
  exact {}

/-- The GroundTheory algebraic prolongation and the spectral prolongation
    used in the actual Frobenius computation have the same integral ring. -/
theorem same_closure_valuation_ring :
    let := isNonarchimedeanLocalField K v
    letI := GroundTheory.LocalField.algebraicValuativeRel F Ω
    (ValuativeRel.valuation Ω).valuationSubring =
      (SpectralAdicProlongation.closureValuation K v).valuationSubring := by
  let := isNonarchimedeanLocalField K v
  let w := SpectralAdicProlongation.closureValuation K v
  let rel := ValuativeRel.ofValuation w
  have he : (w.comap (algebraMap F Ω)).IsEquiv Valued.v :=
    (Valuation.isEquiv_iff_valuationSubring _ _).mpr (SpectralAdicProlongation.comap_closureValuation K v)
  have hext : @ValuativeExtension F Ω _ _ inferInstance rel _ := by
    constructor
    intro a b
    exact he.le_iff_le
  let rel' := GroundTheory.LocalField.algebraicValuativeRel F Ω
  let := GroundTheory.LocalField.algebraicValuativeRel_valuativeExtension F Ω
  have h := GroundTheory.LocalField.valuativeRel_eq_of_isAlgebraic F
    (v₁ := rel') (v₂ := rel) inferInstance hext
  change (@ValuativeRel.valuation Ω _ rel').valuationSubring = w.valuationSubring
  rw [h]
  let : ValuativeRel Ω := rel
  let := Valuation.Compatible.ofValuation w
  exact (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (ValuativeRel.isEquiv (ValuativeRel.valuation Ω) w)

#print axioms isCompact_adicCompletionIntegers
#print axioms isNonarchimedeanLocalField
#print axioms same_closure_valuation_ring

end LiftingAudit.ActualAdicLocalField
