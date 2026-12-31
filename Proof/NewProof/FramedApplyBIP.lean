module

public import NewProof.FramedBIP

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Applying the explicit BIP input after constructing the enlarged functor
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped Padic MvPowerSeries.WithPiTopology

variable {W S B k L G n : Type} [CommRing W] [CommRing S] [CommRing B]
    [Field k] [Field L] [Group G] [Fintype n] [DecidableEq n]
    [Algebra W S] [Algebra S B] [IsLocalRing B] [TopologicalSpace B] [TopologicalSpace G]
    {rW : W →+* k} {rS : S →+* L} {β : G →* GL n k} {ψ : G →* Wˣ}

theorem core_local [IsLocalRing S] {β : G →* GL n L} {ψ : G →* Sˣ}
    (N : FramedArtinCore433 (R := B) rS ψ β) (hs : Function.Surjective rS) :
    IsLocalHom (algebraMap S B) := by
  apply ((local_hom_TFAE _).out 1 5).mpr
  rw [← N.residueKernel,RingHom.comap_ker,N.residueCoefficient,ker_eq_maximalIdeal rS hs]

omit [TopologicalSpace G] in
theorem det_transport {i : k →+* L} (hr : rS.comp (algebraMap W S) = i.comp rW)
    (hψ : GeneralLinearGroup.det.comp β = (Units.map rW).comp ψ) :
    GeneralLinearGroup.det.comp (transportRep i β) =
      (Units.map rS).comp (transportChar S ψ) := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.det (GeneralLinearGroup.map i (β g)) = _
  rw [GeneralLinearGroup.map_det,show GeneralLinearGroup.det (β g) = _ from DFunLike.congr_fun hψ g]
  exact Units.ext (DFunLike.congr_fun hr (ψ g).val).symm

section
variable {p : ℕ} [Fact p.Prime] {F σ D : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F]
  [Module.Finite ℚ_[p] F] [Nonempty n] [Fintype σ]
  [CommRing D] [IsLocalRing D] [Algebra W D] [TopologicalSpace D]
  [Module.Finite W S] [Module.Free W S]
  [TopologicalSpace W] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [CompactSpace S] [T2Space S] [IsDomain S] [IsDiscreteValuationRing S]
  [Finite L] [CharP L p] [Algebra k L]
  {β₀ : LocalGalois F →* GL n k} {ψ₀ : LocalGalois F →* Wˣ}
  {t : S} {e : MvPowerSeries σ W →ₐ[W] D}

theorem bip_geometry (bip : BIP) (coeff : CoefficientField p F S)
    (hr : rS.comp (algebraMap W S) = (algebraMap k L).comp rW)
    (hs : Function.Surjective rS) (ht : RingHom.ker rS = Ideal.span {t}) (ir : Irreducible t)
    (hc : Continuous (algebraMap W S))
    (simpFac : AbsolutelySimpleFactors (transportRep (algebraMap k L) β₀))
    (cb : IsLocallyConstant β₀) (cp : IsLocallyConstant ψ₀)
    (hp : GeneralLinearGroup.det.comp β₀ = (Units.map rW).comp ψ₀)
    (M : FramedArtinCore433 (R := D) rW ψ₀ β₀) (he : Topology.IsQuotientMap e) :
    FibreGeometry L (extendedQuotient S (RingHom.ker e)) t
      ((Fintype.card n ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1)) := by
  obtain ⟨hQ,N,_,_⟩ := extended_core M he hc hr hs
  let Q := extendedQuotient S (RingHom.ker e)
  let : IsLocalRing Q := hQ
  exact bip p F n S L coeff (compactNoetherianLocal_isAdic433 S)
    (compactNoetherianLocal_isAdicComplete433 S) rS t hs ht ir _ _
    (cb.comp (GeneralLinearGroup.map (algebraMap k L))) simpFac
    (cp.comp (Units.map (algebraMap W S).toMonoidHom)) (det_transport hr hp) Q (core_local N hs) N
end

#print axioms bip_geometry
end NewProof.Framed
