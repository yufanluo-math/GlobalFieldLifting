module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import OriginalUnrestrictedFramedArtinFromFiniteGenerators433
public import FramedArtinCoreOfDeterminantQuotient433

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

/-- A fixed determinant is represented on the literal original Galois
group as soon as one finite tuple generates modulo a subgroup killed by
all Artin lifts. The construction uses power series in the entries of
those original generator matrices, then their common evaluation quotient
and the literal fixed-determinant quotient. -/
theorem originalFramedArtinCore_fromFiniteGenerators433
    (rS : S →+* k) (rsur : Function.Surjective rS) (crS : IsLocallyConstant rS)
    (barρ : G →* GL ι k) (cbar : IsLocallyConstant barρ)
    (ψ : G →* Sˣ) (hψ : GeneralLinearGroup.det.comp barρ = (Units.map rS).comp ψ)
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (trivial : ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
      ∀ g ∈ K, ρ.val g = 1) :
    let P := MvPowerSeries (T × ι × ι) S
    ∃ (I : Ideal P) (J : Ideal (P ⧸ I)) (hB : IsLocalRing ((P ⧸ I) ⧸ J)), letI := hB;
      Nonempty (FramedArtinCore433 (R := (P ⧸ I) ⧸ J) rS ψ barρ) := by
  obtain ⟨I, hQ, rQ, U, hNoeth, hComplete, hAdic, hKer, hSur, hrS, cU, rU, represents⟩ :=
    originalUnrestrictedFramedArtin_fromFiniteGenerators433 rS rsur crS barρ cbar T K dense trivial
  let : IsLocalRing (MvPowerSeries (T × ι × ι) S ⧸ I) := hQ
  let Q := MvPowerSeries (T × ι × ι) S ⧸ I
  let : IsNoetherianRing Q := hNoeth
  let : IsAdicComplete (maximalIdeal Q) Q := hComplete
  let δ := (Units.map (algebraMap S Q).toMonoidHom).comp ψ
  let J := determinantRelationIdeal U δ
  obtain ⟨hB, core, _, _⟩ := framedArtinCore_of_determinantQuotient433
    hAdic rS rQ hKer hSur
    hrS barρ ψ hψ U cU rU (by
      intro A _ _ _ _ _ _ rA hker hsur hs ρ cρ rρ
      let A' : FramedArtinTarget433 rS := {
        carrier := A
        residue := rA
        ker_residue := hker
        surj_residue := hsur
        scalar_residue := hs
      }
      exact represents A' ⟨ρ, cρ, rρ⟩)
  exact ⟨I, J, hB, ⟨core⟩⟩

#print axioms originalFramedArtinCore_fromFiniteGenerators433

end LiftingCharZero.PadicFixedDeterminant
