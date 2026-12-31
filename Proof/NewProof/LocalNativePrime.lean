module

public import NumberFieldSpectralNativeInertia
public import SelectedInertiaIdentification
public import GroundTheory.ProfiniteCohomology.GlobalClassFormation.IdeleCohomology.Ramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The compatibility of prime ideals and local embeddings, isolated
from the prior proof's NumberFieldHeightOneFrobeniusFrame (18–43) and
NumberFieldEmbeddingFrobeniusFrame (22–90) and checked independently. -/
noncomputable section
namespace NewProof.Local.Native
open NumberField IsDedekindDomain IsLocalRing GroundTheory.ProfCoh GroundTheory.Global
  GroundTheory.LocalField LiftingAudit LiftingAudit.NumberField LiftingAudit.AdicPrimeNorm
  LiftingAudit.SpectralAdicProlongation LiftingAudit.CompletionCutoutResidue
  LiftingAudit.SelectedFrobeniusIdentification ActualFramedChebotarev

set_option maxSynthPendingDepth 2
set_option quotPrecheck false

theorem numberField_atPrime_arithFrobAt
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    AtPrime (𝓞 K) (𝓞 L) K L v ⟨w.asIdeal, w.isPrime, hw⟩
      (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) := by
  let σ := arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal
  let : w.asIdeal.LiesOver v.asIdeal := hw
  constructor
  · change v.asIdeal.ramificationIdx' w.asIdeal = 1
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot]
    exact he
  · intro x
    have hg : galRestrict (𝓞 K) K L (𝓞 L) σ x = σ • x := by
      apply IsIntegralClosure.algebraMap_injective (𝓞 L) (𝓞 K) L
      rw [algebraMap_galRestrict_apply]
      rfl
    change Ideal.Quotient.mk w.asIdeal (galRestrict (𝓞 K) K L (𝓞 L) σ x) =
      Ideal.Quotient.mk w.asIdeal x ^ Nat.card (𝓞 K ⧸ v.asIdeal)
    rw [hg, ← map_pow]
    apply Ideal.Quotient.eq.mpr
    have hf := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) x
    change (σ • x - x ^ Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K))) ∈ w.asIdeal at hf
    rw [← hw.over] at hf
    exact hf

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "W" => Valuation.valuationSubring (closureValuation K v)
local notation "O" => v.adicCompletionIntegers K

local instance : Algebra K Ω :=
  IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F Ω :=
  IntermediateField.isScalarTower (R := K) (separableClosure F (AlgebraicClosure F))

private abbrev numberFieldEmbeddingResidue (j : L →ₐ[K] Ω) :=
  cutoutResidue K v W (comap_closureValuation K v) (𝓞 L) L j

omit [NumberField L] in
theorem numberField_embedding_center_under (j : L →ₐ[K] Ω) :
    (RingHom.ker (numberFieldEmbeddingResidue v j)).under (𝓞 K) = v.asIdeal := by
  change RingHom.ker ((numberFieldEmbeddingResidue v j).comp (algebraMap (𝓞 K) (𝓞 L))) = _
  unfold numberFieldEmbeddingResidue
  rw [cutoutResidue_base, RingHom.ker_comp_of_injective _ (baseResidueMap K v W
    (comap_closureValuation K v)).injective, reduction_kernel]

def numberFieldEmbeddingPrime (j : L →ₐ[K] Ω) : HeightOneSpectrum (𝓞 L) where
  asIdeal := RingHom.ker (numberFieldEmbeddingResidue v j)
  isPrime := RingHom.ker_isPrime (numberFieldEmbeddingResidue v j)
  ne_bot := by
    intro hb
    apply v.ne_bot
    rw [← numberField_embedding_center_under v j, hb]
    simp

omit [NumberField L] in
theorem numberField_embeddingPrime_liesOver (j : L →ₐ[K] Ω) :
    (numberFieldEmbeddingPrime v j).asIdeal.LiesOver v.asIdeal :=
  ⟨(numberField_embedding_center_under v j).symm⟩

variable [IsGalois K L]

theorem numberField_frobenius_and_inertia_of_embeddingPrime (j : L →ₐ[K] Ω)
    (he : (numberFieldEmbeddingPrime v j).asIdeal.ramificationIdx (𝓞 K) = 1) :
    (∀ φ : Gal(Ω/F), unramifiedDegree F Ω φ = Multiplicative.ofAdd 1 →
      decompHom F j φ = arithFrobAt (𝓞 K) Gal(L/K) (numberFieldEmbeddingPrime v j).asIdeal) ∧
    (∀ τ : Gal(Ω/F), unramifiedDegree F Ω τ = 1 → decompHom F j τ = 1) := by
  let w := numberFieldEmbeddingPrime v j
  let P : Ideal.primesOver v.asIdeal (𝓞 L) :=
    ⟨w.asIdeal, w.isPrime, numberField_embeddingPrime_liesOver v j⟩
  have hs := numberField_atPrime_arithFrobAt v w (numberField_embeddingPrime_liesOver v j) he
  let reduce := numberFieldEmbeddingResidue v j
  let : Fintype (IsLocalRing.ResidueField O) := Fintype.ofFinite _
  constructor
  · intro φ hφ
    refine eq_selected_of_local_residue (𝓞 K) (𝓞 L) K L v P reduce rfl hs (fun x => ?_)
    rw [show reduce (galRestrict (𝓞 K) K L (𝓞 L) (decompHom F j φ) x) =
      toDecomposition K v φ • reduce x from cutoutResidue_action K v W
        (comap_closureValuation K v) (𝓞 L) L j (toDecomposition K v φ) x]
    simpa only [pow_one, Nat.card_eq_fintype_card] using
      numberField_spectral_residuePower_of_nativeDegree v φ 1 (by simpa using hφ) (reduce x)
  · intro τ hτ
    refine eq_one_of_local_inertia (𝓞 K) (𝓞 L) K L v P reduce rfl hs (fun x => ?_)
    rw [show reduce (galRestrict (𝓞 K) K L (𝓞 L) (decompHom F j τ) x) =
      toDecomposition K v τ • reduce x from cutoutResidue_action K v W
        (comap_closureValuation K v) (𝓞 L) L j (toDecomposition K v τ) x]
    simpa only [pow_zero, pow_one] using
      numberField_spectral_residuePower_of_nativeDegree v τ 0 (by simpa using hτ) (reduce x)

#print axioms numberField_embeddingPrime_liesOver
#print axioms numberField_frobenius_and_inertia_of_embeddingPrime

end NewProof.Local.Native
