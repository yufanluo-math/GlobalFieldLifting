module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FramedArtinLiftsKillTheCommonLocalProPKernel433
public import OriginalFramedArtinCoreFromFiniteGenerators433
public import GroundTheory.GlobalFields.LocalFieldAtPlace
public import WittPrimeAdicCompact433
public import AFiniteSetTopologicallyGeneratesTheOriginalCompactGroupModuloItsMaximalProPKernel433
public import AdjoiningTheResidualCosetRepresentativesGeneratesTheOriginalFramedQuotient433
public import TheNontrivialOrderPCharactersOfTheGivenOpenLocalGaloisGroupAreFinite433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open LiftingAudit GroundTheory.ProfCoh Matrix

set_option Elab.async false
set_option maxHeartbeats 850000

variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  {S k ι : Type} [CommRing S] [Field k] [Finite k] [Fintype ι] [DecidableEq ι]
  (p : ℕ) [Fact p.Prime] [CharP k p]

/-- On the literal local Galois group the finite tuple generates modulo
the original pro-p kernel of the residual kernel. Every Artin framed
lift kills that same subgroup on the original group. -/
theorem originalLocalFramedArtin_generators433
    (away : (p : F) ≠ 0) (rS : S →+* k)
    (β : Gal(Ω/F) →* GL ι k) (cβ : IsLocallyConstant β) :
    let N := originalKernelOfTheMaximalLocalProPQuotient433 β.ker p
    let K := N.map β.ker.subtype
    ∃ T : Finset Gal(Ω/F),
      (Subgroup.closure ((T : Set Gal(Ω/F)) ∪ (K : Set Gal(Ω/F)))).topologicalClosure = ⊤ ∧
      ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A β), ∀ g ∈ K, ρ.val g = 1 := by
  let H : OpenSubgroup Gal(Ω/F) := ⟨β.ker, cβ.isOpen_fiber 1⟩
  let : CompactSpace Gal(Ω/F) := (galois_isProfinite F Ω).1
  let : CompactSpace β.ker := isCompact_iff_compactSpace.mp H.isClosed.isCompact
  let : Finite (GL ι k) :=
    Finite.of_injective (fun M : GL ι k => (M : Matrix ι ι k)) Units.val_injective
  let : Finite (Gal(Ω/F) ⧸ β.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange β).symm.toEquiv
  let := theNontrivialOrderPCharactersOfTheGivenOpenLocalGaloisGroupAreFinite433 F Ω H p away
  obtain ⟨S₀, gen⟩ :=
    aFiniteSetTopologicallyGeneratesTheOriginalCompactGroupModuloItsMaximalProPKernel433 β.ker p
  let N := originalKernelOfTheMaximalLocalProPQuotient433 β.ker p
  obtain ⟨T, hT⟩ := adjoiningTheResidualCosetRepresentativesGeneratesTheOriginalFramedQuotient433
    β.ker N S₀ gen
  refine ⟨T, hT, ?_⟩
  intro A ρ
  exact framedArtinLift_killsCommonLocalProPKernel433 p rS β N
    (fun P _ _ f cf hP => originalProPKernelInEveryLocallyConstantPGroupReading433 p f cf
      (hP.to_subgroup f.range))
    A ρ

end LiftingCharZero.PadicFixedDeterminant

namespace LiftingAudit.NumberField

open _root_.NumberField IsDedekindDomain Matrix LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  {S k ι : Type} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [IsLocalRing S] [IsNoetherianRing S] [CompactSpace S] [T2Space S]
  [Field k] [Finite k] [Fintype ι] [DecidableEq ι]

local notation "Fᵥ" => v.adicCompletion K
local notation "Gᵥ" => Gal(AlgebraicClosure Fᵥ/Fᵥ)

/-- The actual original number-field completion has its framed Artin core,
constructed from the original matrices and fixed character. -/
theorem originalVAdicFramedArtinCore433
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (rS : S →+* k) (rsur : Function.Surjective rS) (crS : IsLocallyConstant rS)
    (β : Gᵥ →* GL ι k) (cβ : IsLocallyConstant β)
    (ψ : Gᵥ →* Sˣ) (hψ : GeneralLinearGroup.det.comp β = (Units.map rS).comp ψ) :
    ∃ T : Finset Gᵥ, let P := MvPowerSeries (T × ι × ι) S
      ∃ (I : Ideal P) (J : Ideal (P ⧸ I)) (hR : IsLocalRing ((P ⧸ I) ⧸ J)), letI := hR;
        Nonempty (FramedArtinCore433 (R := (P ⧸ I) ⧸ J) rS ψ β) := by
  let : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K Fᵥ).injective
  have hp : (p : Fᵥ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨T, hT, hker⟩ := originalLocalFramedArtin_generators433
    Fᵥ (AlgebraicClosure Fᵥ) p hp rS β cβ
  exact ⟨T, originalFramedArtinCore_fromFiniteGenerators433 rS rsur crS β cβ ψ hψ T _
    hT hker⟩

section Witt

variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable [UniformSpace (WittVector p k)] [IsUniformAddGroup (WittVector p k)]
  [IsTopologicalRing (WittVector p k)]

local notation "W" => WittVector p k
local notation "resW" => (WittVector.constantCoeff : W →+* k)

/-- The actual Witt Artin core on the original number-field completion. -/
theorem originalVAdicWittFramedArtinCore433
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W)))
    (β : Gᵥ →* GL ι k) (cβ : IsLocallyConstant β)
    (ψ : Gᵥ →* Wˣ) (hψ : GeneralLinearGroup.det.comp β = (Units.map resW).comp ψ) :
    ∃ T : Finset Gᵥ, let P := MvPowerSeries (T × ι × ι) W
      ∃ (I : Ideal P) (J : Ideal (P ⧸ I)) (hR : IsLocalRing ((P ⧸ I) ⧸ J)), letI := hR;
        Nonempty (FramedArtinCore433 (R := (P ⧸ I) ⧸ J) resW ψ β) := by
  let : CompactSpace W := witt_compactSpace_primeAdic433 p k hW
  let : T2Space W := (hW.isAdicComplete_iff.mp inferInstance).2
  have hsur := WittVector.constantCoeff_surjective p (R := k)
  have hker := IsLocalRing.ker_eq_maximalIdeal resW hsur
  have hMax : IsLocalRing.maximalIdeal W = Ideal.span ({(p : W)} : Set W) :=
    hker.symm.trans WittVector.ker_constantCoeff
  have hAdic : IsAdic (IsLocalRing.maximalIdeal W) := hMax.symm ▸ hW
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  have hRes : IsLocallyConstant resW := (IsLocallyConstant.iff_continuous _).2
    (continuous_adic_to_Artin_of_ideal_map433 resW hAdic
      (IsLocalRing.map_maximalIdeal_of_surjective resW hsur).le)
  exact originalVAdicFramedArtinCore433 v p resW hsur hRes β cβ ψ hψ

end Witt

#print axioms LiftingCharZero.PadicFixedDeterminant.originalLocalFramedArtin_generators433
#print axioms originalVAdicFramedArtinCore433
#print axioms originalVAdicWittFramedArtinCore433

end LiftingAudit.NumberField
