module

public import FramedArtinCore433
public import CompleteLocalCoefficientQuotient433
public import FixedDeterminantArtinRepresentability433
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing
open scoped Topology

universe u

variable {S k R G ι : Type u} [CommRing S] [Field k]
  [CommRing R] [IsLocalRing R] [Algebra S R]
  [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

private theorem determinantQuotientAdic433 (I : Ideal R)
    [IsLocalRing (R ⧸ I)] (hR : IsAdic (maximalIdeal R)) :
    IsAdic (maximalIdeal (R ⧸ I)) := by
  let q := Ideal.Quotient.mk I
  have hq := QuotientRing.isOpenQuotientMap_mk I
  have hmap (n : ℕ) :
      q '' (↑(maximalIdeal R ^ n) : Set R) =
        (↑(maximalIdeal (R ⧸ I) ^ n) : Set (R ⧸ I)) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow]
    ext x
    simp only [Set.mem_image, SetLike.mem_coe,
      Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective]
  obtain ⟨hOpen, hSmall⟩ := isAdic_iff.mp hR
  refine isAdic_iff.mpr ⟨fun n => ?_, fun V hV => ?_⟩
  · rw [← hmap]
    exact hq.isOpenMap _ (hOpen n)
  · have hV' : q ⁻¹' V ∈ 𝓝 (0 : R) := by
      apply hq.continuous.continuousAt.preimage_mem_nhds
      simpa only [map_zero] using hV
    obtain ⟨n, hn⟩ := hSmall _ hV'
    refine ⟨n, ?_⟩
    rw [← hmap]
    exact Set.image_subset_iff.mpr hn

/-- From the unrestricted framed Artin representing data, impose the literal
determinant on all group elements. The quotient supplies every field of
`FramedArtinCore433`, with the original universal matrices reduced along
the actual coefficient quotient. -/
theorem framedArtinCore_of_determinantQuotient433
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (hR : IsAdic (maximalIdeal R)) (rS : S →+* k) (rR : R →+* k)
    (hrker : RingHom.ker rR = maximalIdeal R) (hrsur : Function.Surjective rR)
    (hrS : rR.comp (algebraMap S R) = rS)
    (barρ : G →* GL ι k) (ψ : G →* Sˣ)
    (hψ : GeneralLinearGroup.det.comp barρ = (Units.map rS).comp ψ)
    (U : G →* GL ι R) (cU : Continuous U)
    (rU : (GeneralLinearGroup.map rR).comp U = barρ)
    (represents :
      ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra S A]
        [TopologicalSpace A] [DiscreteTopology A] (rA : A →+* k),
        RingHom.ker rA = maximalIdeal A → Function.Surjective rA →
        rA.comp (algebraMap S A) = rS →
        ∀ (ρ : G →* GL ι A), Continuous ρ → (GeneralLinearGroup.map rA).comp ρ = barρ →
          ∃! f : R →ₐ[S] A, Continuous f ∧ rA.comp f.toRingHom = rR ∧
            (GeneralLinearGroup.map f.toRingHom).comp U = ρ) :
    let I := determinantRelationIdeal U ((Units.map (algebraMap S R).toMonoidHom).comp ψ)
    ∃ hQ : IsLocalRing (R ⧸ I), letI := hQ;
    ∃ M : FramedArtinCore433 (R := R ⧸ I) rS ψ barρ,
      M.residue.comp (Ideal.Quotient.mk I) = rR ∧
      M.universal.val = (GeneralLinearGroup.map (Ideal.Quotient.mk I)).comp U := by
  let δ := (Units.map (algebraMap S R).toMonoidHom).comp ψ
  let I := determinantRelationIdeal U δ
  let Q := R ⧸ I
  let q : R →+* Q := Ideal.Quotient.mk I
  have hres : I ≤ RingHom.ker rR := by
    apply (determinantRelationIdeal_le_ker_iff U δ rR).mpr
    rw [rU, hψ]
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact (DFunLike.congr_fun hrS (ψ g).val).symm
  have hI : I ≠ ⊤ := by
    intro h
    have hh := hres (h ▸ (show (1 : R) ∈ (⊤ : Ideal R) from trivial))
    change rR 1 = 0 at hh
    exact one_ne_zero ((map_one rR).symm.trans hh)
  obtain ⟨hNoeth, hQ, hComplete⟩ := completeLocalCoefficient_quotient433 I hI
  let : IsLocalRing Q := hQ
  let rQ : Q →+* k := Ideal.Quotient.lift I rR hres
  have hQr : rQ.comp q = rR := rfl
  have hQker : RingHom.ker rQ = maximalIdeal Q := by
    rw [Ideal.ker_quotient_lift, hrker,
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
  have hQsur : Function.Surjective rQ := fun y => by
    obtain ⟨x, rfl⟩ := hrsur y
    exact ⟨q x, rfl⟩
  have hQrS : rQ.comp (algebraMap S Q) = rS := hrS
  let UQ := (GeneralLinearGroup.map q).comp U
  have hUQdet : GeneralLinearGroup.det.comp UQ = (Units.map (algebraMap S Q).toMonoidHom).comp ψ :=
    (determinantRelationIdeal_le_ker_iff U δ q).mp (by
      change I ≤ RingHom.ker (Ideal.Quotient.mk I)
      rw [Ideal.mk_ker])
  have hUQres : (GeneralLinearGroup.map rQ).comp UQ = barρ := by
    rw [map_representation_comp, hQr, rU]
  let MQ : FramedArtinCore433 (R := Q) rS ψ barρ := {
    noetherian := hNoeth
    complete := hComplete
    adic := determinantQuotientAdic433 I hR
    residue := rQ
    residueKernel := hQker
    residueSurjective := hQsur
    residueCoefficient := hQrS
    universal := ⟨UQ, continuous_fixedDeterminantQuotientRepresentation U cU δ, hUQdet, hUQres⟩
    representsArtin := by
      intro A _ _ _ _ _ _ rA hAker hAsur hAS ρ
      obtain ⟨f, hf, hfu⟩ := represents A rA hAker hAsur hAS ρ.val ρ.property.1 ρ.property.2.2
      have hRf : ∃! f : R →+* A, Continuous f ∧
          f.comp (algebraMap S R) = algebraMap S A ∧ rA.comp f = rR ∧
          (GeneralLinearGroup.map f).comp U = ρ.val := by
        refine ⟨f.toRingHom, ⟨hf.1, RingHom.ext f.commutes, hf.2⟩, ?_⟩
        intro g hg
        let gA : R →ₐ[S] A := { g with commutes' := DFunLike.congr_fun hg.2.1 }
        exact congrArg AlgHom.toRingHom (hfu gA ⟨hg.1, hg.2.2⟩)
      obtain ⟨f, hf, hfu⟩ := fixedDeterminantArtin_of_framed433 (algebraMap S R)
        (algebraMap S A) rR rA ψ U ρ.val ρ.property.2.1 hRf rQ hQr
      let fA : Q →ₐ[S] A := { f with commutes' := DFunLike.congr_fun hf.2.1 }
      refine ⟨fA, ⟨hf.1, hf.2.2⟩, ?_⟩
      intro g hg
      apply AlgHom.ext
      intro x
      have hEq := hfu g.toRingHom ⟨hg.1, RingHom.ext g.commutes, hg.2⟩
      change g.toRingHom x = f x
      exact DFunLike.congr_fun hEq x
  }
  exact ⟨hQ, MQ, hQr, rfl⟩

#print axioms framedArtinCore_of_determinantQuotient433

end LiftingCharZero.PadicFixedDeterminant
