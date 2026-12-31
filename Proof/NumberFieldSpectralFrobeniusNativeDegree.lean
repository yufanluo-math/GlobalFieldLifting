module

public import NativeDegreeFromResiduePower
public import SpectralAdicProlongation
public import AdicResidueBase
public import CompletionCutoutResidue
public import GroundTheory.GlobalFields.KummerTheory.LocalIndexAtPlace

@[expose] public section


/-! The spectral residue action used for the selected prime gives
the native unramified degree used in the arithmetic Cartier test. -/

noncomputable section

namespace LiftingAudit

open IsDedekindDomain IsLocalRing NumberField GroundTheory.Global GroundTheory.LocalField ValuativeRel
open SpectralAdicProlongation CompletionCutoutResidue

set_option maxSynthPendingDepth 1
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K
local notation "W" => Valuation.valuationSubring (closureValuation K v)
local notation "relW" => comap_closureValuation K v

/-- The arithmetic Frobenius of the selected spectral residue model
has native unramified degree one on the same local field. -/
theorem numberFieldSpectralFrobenius_nativeDegree (φ : Gal(Ω/F))
    (hφ : ∀ y : IsLocalRing.ResidueField W,
      toDecomposition K v φ • y = y ^ Nat.card (IsLocalRing.ResidueField O)) :
    unramifiedDegree F Ω φ = Multiplicative.ofAdd 1 := by
  let e := IsLocalRing.ResidueField.mapEquiv (integerEquivAdicCompletionIntegers v)
  let ι := (baseResidueMap K v W relW).comp e.toRingHom
  let φW := (MulSemiringAction.toRingAut _ W (toDecomposition K v φ)).toRingHom
  have hφW (y : W) : ((φW y : W) : Ω) = φ (y : Ω) := rfl
  have hcard : Nat.card 𝓀[F] = Nat.card (IsLocalRing.ResidueField O) := Nat.card_congr e.toEquiv
  have hw (y : W) : IsLocalRing.residue W (φW y) = (IsLocalRing.residue W y) ^ Nat.card 𝓀[F] ^ 1 := by
    change IsLocalRing.residue W (toDecomposition K v φ • y) = _
    rw [IsLocalRing.ResidueField.residue_smul, pow_one, hcard]
    exact hφ _
  simpa using nativeDegree_of_residuePower W ι φ φW hφW 1 hw

#print axioms numberFieldSpectralFrobenius_nativeDegree

end LiftingAudit
