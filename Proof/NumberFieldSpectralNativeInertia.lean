module

public import NumberFieldSpectralFrobeniusNativeDegree
public import AdicResidueMinpoly

@[expose] public section


/-! Native inertia and inertia of the chosen spectral prolongation
define the same subgroup in the same separable local closure. -/

noncomputable section

namespace LiftingAudit.NumberField

open _root_.NumberField IsDedekindDomain IsLocalRing GroundTheory.Global GroundTheory.LocalField
  GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
  ValuativeRel SpectralAdicProlongation
  CompletionCutoutResidue AdicResidueMinpoly

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K
local notation "W" => Valuation.valuationSubring (closureValuation K v)
local notation "D" => ValuationSubring.decompositionSubgroup F W

theorem numberField_spectral_residuePower_of_nativeDegree (τ : Gal(Ω/F)) (a : ℕ)
    (h : unramifiedDegree F Ω τ = Multiplicative.ofAdd (a : ProfiniteInteger)) :
    ∀ y : IsLocalRing.ResidueField W,
      toDecomposition K v τ • y = y ^ Nat.card (IsLocalRing.ResidueField O) ^ a := by
  let e := IsLocalRing.ResidueField.mapEquiv (integerEquivAdicCompletionIntegers v)
  let r := baseResidueMap K v W (comap_closureValuation K v)
  let ι := r.comp e.toRingHom
  let τW := MulSemiringAction.toRingAut D W (toDecomposition K v τ)
  have hτW (x : W) : ((τW x : W) : Ω) = τ (x : Ω) := rfl
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField O) := e.toRingHom.toAlgebra
  let : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) := r.toAlgebra
  let : Algebra 𝓀[F] (IsLocalRing.ResidueField W) := ι.toAlgebra
  let : IsScalarTower 𝓀[F] (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite 𝓀[F] (IsLocalRing.ResidueField O) :=
    Module.Finite.of_surjective (Algebra.linearMap 𝓀[F] _) e.surjective
  let : Algebra.IsAlgebraic (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) :=
    isAlgebraic_residue K v
  have hAlg : Algebra.IsAlgebraic 𝓀[F] (IsLocalRing.ResidueField W) :=
    Algebra.IsAlgebraic.trans 𝓀[F] (IsLocalRing.ResidueField O) _
  have hcard : Nat.card 𝓀[F] = Nat.card (IsLocalRing.ResidueField O) := Nat.card_congr e.toEquiv
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [← hcard, ← ResidueField.residue_smul]
  exact residuePower_of_nativeDegree W ι hAlg τ τW hτW a h (IsLocalRing.residue W x)

theorem numberField_spectral_inertia_iff_nativeDegree (τ : Gal(Ω/F)) :
    toDecomposition K v τ ∈ ValuationSubring.inertiaSubgroup F W ↔
      unramifiedDegree F Ω τ = 1 := by
  let e := IsLocalRing.ResidueField.mapEquiv (integerEquivAdicCompletionIntegers v)
  let r := baseResidueMap K v W (comap_closureValuation K v)
  let ι := r.comp e.toRingHom
  let τW := MulSemiringAction.toRingAut D W (toDecomposition K v τ)
  have hτW (x : W) : ((τW x : W) : Ω) = τ (x : Ω) := rfl
  constructor
  · intro h
    have hres (x : W) : IsLocalRing.residue W (τW x) =
        (IsLocalRing.residue W x) ^ Nat.card 𝓀[F] ^ 0 := by
      rw [pow_zero, pow_one]
      change IsLocalRing.residue W (toDecomposition K v τ • x) = _
      rw [ResidueField.residue_smul]
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp h) _
    simpa using nativeDegree_of_residuePower W ι τ τW.toRingHom hτW 0 hres
  · intro h
    apply MonoidHom.mem_ker.mpr
    ext y
    change toDecomposition K v τ • y = y
    have hres := numberField_spectral_residuePower_of_nativeDegree v τ 0 (by simpa using h) y
    simpa only [pow_zero, pow_one] using hres

#print axioms numberField_spectral_residuePower_of_nativeDegree
#print axioms numberField_spectral_inertia_iff_nativeDegree

end LiftingAudit.NumberField
