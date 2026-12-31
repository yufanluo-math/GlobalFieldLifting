module

public import BIPFixedDeterminantInput433
public import FramedFixedDetCoefficientMaps433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing

universe u

variable {S k R G ι : Type u}
  [CommRing S] [Field k] [CommRing R] [IsLocalRing R]
  [Algebra S R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [Fintype ι] [DecidableEq ι]

/-- The portion of the framed fixed-determinant input needed for comparing
two actual complete coefficient rings through Artin targets. -/
structure FramedArtinCore433 (rS : S →+* k) (ψ : G →* Sˣ) (barρ : G →* GL ι k) where
  noetherian : IsNoetherianRing R
  complete : IsAdicComplete (maximalIdeal R) R
  adic : IsAdic (maximalIdeal R)
  residue : R →+* k
  residueKernel : RingHom.ker residue = maximalIdeal R
  residueSurjective : Function.Surjective residue
  residueCoefficient : residue.comp (algebraMap S R) = rS
  universal : FramedFixedDetRep433 ψ barρ residue
  representsArtin :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra S A]
      [TopologicalSpace A] [DiscreteTopology A] (rA : A →+* k),
      RingHom.ker rA = maximalIdeal A → Function.Surjective rA →
      rA.comp (algebraMap S A) = rS →
      ∀ (ρ : FramedFixedDetRep433 ψ barρ rA),
        ∃! f : R →ₐ[S] A, Continuous f ∧ rA.comp f.toRingHom = residue ∧
          (GeneralLinearGroup.map f.toRingHom).comp universal.val = ρ.val

variable {σ : Type u} [Fintype σ] [IsLocalRing S]
  [TopologicalSpace S] [IsTopologicalRing S]
  {rS : S →+* k} {π : S} {ψ : G →* Sˣ} {barρ : G →* GL ι k} {r d : ℕ}

omit [IsLocalRing S] [IsTopologicalRing S] in
/-- The actual BIP input has the same residue on scalars, by its evaluated
constant-coefficient identity. -/
theorem bip_residue_on_coefficient433
    (M : BIPFixedDeterminantInput433 (B := R) (σ := σ) rS π barρ ψ r d) :
    M.residue.comp (algebraMap S R) = rS := by
  apply RingHom.ext
  intro a
  have e := DFunLike.congr_fun M.residueOfEvaluation (MvPowerSeries.C (σ := σ) a)
  change M.residue (M.evaluate (MvPowerSeries.C (σ := σ) a)) =
    rS (MvPowerSeries.constantCoeff (MvPowerSeries.C (σ := σ) a)) at e
  rw [MvPowerSeries.constantCoeff_C] at e
  have hC : M.evaluate (MvPowerSeries.C (σ := σ) a) = algebraMap S R a :=
    M.evaluate.commutes a
  rw [hC] at e
  exact e

/-- Retain the actual universal representation when passing from the BIP
input to its Artin representing description. -/
def bip_framedArtinCore433
    (M : BIPFixedDeterminantInput433 (B := R) (σ := σ) rS π barρ ψ r d) :
    FramedArtinCore433 (R := R) rS ψ barρ where
  noetherian := M.noetherian
  complete := M.complete
  adic := M.topology
  residue := M.residue
  residueKernel := M.residueKernel
  residueSurjective := M.residueSurjective
  residueCoefficient := bip_residue_on_coefficient433 M
  universal := ⟨M.universal, M.universalContinuous, M.universalDeterminant, M.universalReduction⟩
  representsArtin := by
    intro A _ _ _ _ _ _ rA hker hsurj hcoeff ρ
    exact M.representsArtin A rA hker hsurj hcoeff ρ.val ρ.property.1 ρ.property.2.1 ρ.property.2.2

#print axioms bip_residue_on_coefficient433
#print axioms bip_framedArtinCore433

end LiftingCharZero.PadicFixedDeterminant
