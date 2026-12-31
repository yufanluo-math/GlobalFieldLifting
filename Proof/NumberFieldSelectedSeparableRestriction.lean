module

public import NumberFieldSelectedEmbeddingCenter
public import SelectedFrobeniusIdentification
public import ActualAdicArithmeticFrobenius

@[expose] public section


/-! The original upper prime determines the local embedding and the
literal restriction of its arithmetic Frobenius to the original cutout. -/

noncomputable section

namespace LiftingAudit

open _root_.NumberField IsDedekindDomain IsLocalRing Algebra GroundTheory.ProfCoh
open CompletionCutoutResidue SpectralAdicProlongation SelectedFrobeniusIdentification
  ActualFramedChebotarev FunctionFieldRestrictedLocalization SelectedAdicCenter
  ActualAdicArithmeticFrobenius

set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 550000
set_option quotPrecheck false
set_option hygiene false

variable {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E] [Normal K E]
  (e : E ≃ₐ[K] SeparableClosure K) (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "hw" => comap_closureValuation K v

local instance : Algebra K Ω := IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F Ω := IntermediateField.isScalarTower (R := K)
  (separableClosure F (AlgebraicClosure F))

variable (B : IntermediateField K E) [FiniteDimensional K B] [IsGalois K B]
  (P : Ideal.primesOver v.asIdeal (𝓞 B)) (h : Gal(B / K))

include e in
/-- Keep the upper prime and finite automorphism on the original
intermediate field. -/
theorem numberFieldSelectedSeparableRestriction
    (hFrame : AtPrime (𝓞 K) (𝓞 B) K B v P h) :
    ∃ (ι : E →ₐ[K] Ω) (σ : Gal(Ω / F)),
      (∀ y : ResidueField w, toDecomposition K v σ • y = y ^ Nat.card (ResidueField O)) ∧
        AlgEquiv.restrictNormalHom B (decompHom F ι σ) = h := by
  let : NumberField B := NumberField.of_module_finite K B
  let initial := (closureEmbedding K (𝓞 K) v).comp e.toAlgHom
  obtain ⟨ι, hCenter⟩ := numberFieldSelectedEmbeddingCenter v B P initial
  let : Finite (ResidueField O) := finite_residue_of_atPrime (𝓞 K) (𝓞 B) K B v P hFrame
  let : Fintype (ResidueField O) := Fintype.ofFinite _
  obtain ⟨σ, hσ⟩ := exists_arithmetic_frobenius K v
  have hPower (y : ResidueField w) : toDecomposition K v σ • y = y ^ Nat.card (ResidueField O) := by
    rw [Nat.card_eq_fintype_card]
    exact hσ y
  have hCompare := eq_selected_of_local_residue (𝓞 K) (𝓞 B) K B v P
    (cutoutResidue K v w hw (𝓞 B) B (ι.comp B.val)) hCenter hFrame
    (φ := decompHom F (ι.comp B.val) σ)
    (fun x => (cutoutResidue_action K v w hw (𝓞 B) B (ι.comp B.val) (toDecomposition K v σ) x).trans
      (hσ _))
  rw [decompHom_comp_val] at hCompare
  exact ⟨ι, σ, hPower, hCompare⟩

#print axioms numberFieldSelectedSeparableRestriction

end LiftingAudit
