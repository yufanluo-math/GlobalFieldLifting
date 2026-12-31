module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FramedGeneratorMatricesOverTheOriginalPowerSeries433
public import CompactNoetherianLocalIsAdic433
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing MvPowerSeries

universe u

variable {S k G ι : Type u} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [IsLocalRing S] [IsNoetherianRing S] [CompactSpace S] [T2Space S]
  [Field k] [Finite k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Fintype ι] [DecidableEq ι]

/-- Construct the complete Noetherian unrestricted framed representing ring
with the actual group and residual matrix from a finite generating tuple
modulo a subgroup killed by every Artin point. -/
theorem originalUnrestrictedFramedArtin_fromFiniteGenerators433
    (rS : S →+* k) (rsur : Function.Surjective rS) (crS : IsLocallyConstant rS)
    (barρ : G →* GL ι k) (cbar : IsLocallyConstant barρ)
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (trivial : ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
      ∀ g ∈ K, ρ.val g = 1) :
    let P := MvPowerSeries (T × ι × ι) S
    ∃ (I : Ideal P) (hQ : IsLocalRing (P ⧸ I)), letI := hQ;
      ∃ (rQ : (P ⧸ I) →+* k) (U : G →* GL ι (P ⧸ I)),
        IsNoetherianRing (P ⧸ I) ∧
        IsAdicComplete (maximalIdeal (P ⧸ I)) (P ⧸ I) ∧ IsAdic (maximalIdeal (P ⧸ I)) ∧
        RingHom.ker rQ = maximalIdeal (P ⧸ I) ∧ Function.Surjective rQ ∧
        rQ.comp (algebraMap S (P ⧸ I)) = rS ∧
        Continuous U ∧ (GeneralLinearGroup.map rQ).comp U = barρ ∧
        ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
          ∃! f : (P ⧸ I) →ₐ[S] A.carrier, Continuous f ∧
            A.residue.comp f.toRingHom = rQ ∧ (GeneralLinearGroup.map f.toRingHom).comp U = ρ.val := by
  let σ := T × ι × ι
  let P := MvPowerSeries σ S
  let rP : P →+* k := rS.comp constantCoeff
  obtain ⟨M, eval⟩ := framedGeneratorMatricesOverPowerSeries433 rS (ker_eq_maximalIdeal rS rsur)
    rsur crS (compactNoetherianLocal_isAdic433 S) barρ T
  let : CompactSpace P := inferInstanceAs (CompactSpace ((σ →₀ ℕ) → S))
  let : T2Space P := inferInstanceAs (T2Space ((σ →₀ ℕ) → S))
  obtain ⟨I, rQ, U, hqres, cU, rU, _, represents⟩ :=
    compactDiagonalQuotient_representsFramedArtin433 rS rP barρ cbar T K dense trivial M eval
  let Q := P ⧸ I
  let q := Ideal.Quotient.mk I
  have hrP : Function.Surjective rP := fun x => by
    obtain ⟨a, ha⟩ := rsur x
    exact ⟨C a, (congrArg rS (constantCoeff_C (σ := σ) a)).trans ha⟩
  have hrQ : Function.Surjective rQ := fun x => by
    obtain ⟨a, ha⟩ := hrP x
    exact ⟨q a, (DFunLike.congr_fun hqres a).trans ha⟩
  have hI : I ≠ ⊤ := by
    intro h
    have hq1 : q 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (h ▸ (show (1 : P) ∈ (⊤ : Ideal P) by simp))
    exact one_ne_zero ((map_one rQ).symm.trans ((congrArg rQ hq1).trans (map_zero rQ)))
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI
  let : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsNoetherianRing Q := isNoetherianRing_of_surjective P Q q Ideal.Quotient.mk_surjective
  let : IsClosed (I.toAddSubgroup : Set P) :=
    (Ideal.isCompact_of_fg (IsNoetherian.noetherian I)).isClosed
  let : T1Space Q := QuotientAddGroup.instT1Space (N := I.toAddSubgroup)
  let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  let : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  let : IsAdicComplete (maximalIdeal Q) Q := compactNoetherianLocal_isAdicComplete433 Q
  have hrS : rQ.comp (algebraMap S Q) = rS := by
    apply RingHom.ext
    intro x
    change rQ (q (C x)) = rS x
    exact (DFunLike.congr_fun hqres (C x)).trans (congrArg rS (constantCoeff_C x))
  exact ⟨I, inferInstance, rQ, U, inferInstance, inferInstance,
    compactNoetherianLocal_isAdic433 Q, ker_eq_maximalIdeal rQ hrQ, hrQ, hrS, cU, rU, represents⟩

#print axioms originalUnrestrictedFramedArtin_fromFiniteGenerators433

end LiftingCharZero.PadicFixedDeterminant
