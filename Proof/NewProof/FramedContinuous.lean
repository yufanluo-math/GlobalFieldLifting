module

public import NewProof.FramedTensorQuotient
public import NewProof.FramedScalarFunctor
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuity on the actual coefficient extension

The quotient topology on the original presentation and coefficientwise
continuity give continuity of the base change map. This also gives a
continuous representation after transport.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix
open scoped MvPowerSeries.WithPiTopology

variable {W S B σ : Type*} [CommRing W] [CommRing S] [Algebra W S]
    [Module.Free W S] [Module.Finite W S]
    [CommRing B] [Algebra W B] [TopologicalSpace W] [TopologicalSpace S]
    [TopologicalSpace B] [IsTopologicalRing S]

omit [Algebra W S] [Module.Free W S] [Module.Finite W S] [IsTopologicalRing S] in
theorem continuous_coeff_change {f : W →+* S} (hf : Continuous f) :
    Continuous (MvPowerSeries.map (σ := σ) f) :=
  continuous_pi fun d => hf.comp (WithPiTopology.continuous_coeff W d)

theorem intoExtended_continuous {e : MvPowerSeries σ W →ₐ[W] B}
    (he : Topology.IsQuotientMap e) (hc : Continuous (algebraMap W S)) :
    Continuous (tensorIn (actualTensor S he.surjective)) := by
  apply he.continuous_iff.mpr
  let I := (RingHom.ker e).map (MvPowerSeries.map (algebraMap W S))
  have eq : (tensorIn (actualTensor S he.surjective)) ∘ e =
      (Ideal.Quotient.mk I) ∘ (MvPowerSeries.map (algebraMap W S)) :=
    funext (intoExtended_apply S he.surjective)
  rw [eq]
  exact (QuotientRing.isOpenQuotientMap_mk I).continuous.comp (continuous_coeff_change hc)

universe u

variable {G n : Type u} [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]

omit [Algebra W S] [Module.Free W S] [Module.Finite W S] [IsTopologicalRing S] in
theorem transport_continuous {U : G →* GL n W} {f : W →+* S}
    (cu : Continuous U) (cf : Continuous f) :
    Continuous (transportRep f U) :=
  cf.generalLinearGroup_map.comp cu

#print axioms intoExtended_continuous
end NewProof.Framed
