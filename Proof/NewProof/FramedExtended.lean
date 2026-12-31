module

public import NewProof.FramedComplete
public import FramedArtinCore433
public import AdicArtinMapContinuity433
public import ArtinFramedResidualKernelIsPGroup433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Enlarging the coefficient ring of the actual framed presentation

The extended ideal cuts out a complete local ring representing *all*
Artinian points over the new residue field. The universal matrices agree
with the entrywise images of the original ones.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

universe u
variable {W S B σ k L G n : Type u} [CommRing W] [CommRing S] [CommRing B]
    [Field k] [Field L] [Group G] [Fintype n] [DecidableEq n]
    [Algebra W S] [Algebra W B] [IsLocalRing B]
    [TopologicalSpace G] [TopologicalSpace B]
    {β : G →* GL n k} {ψ : G →* Wˣ}
    {rW : W →+* k} {rS : S →+* L} {i : k →+* L}

theorem core_represents (M : FramedArtinCore433 (R := B) rW ψ β) :
    Represents.{u} β ψ rW M.residue M.universal.val := by
  intro A _ _ _ _ _ _ _ rA hker hsur ha ρ cρ hd hr
  rw [GeneralLinearGroup.map_id] at hr
  exact M.representsArtin A rA hker hsur ha ⟨ρ,cρ,hd,hr⟩

variable [Finite σ] [Module.Free W S] [Module.Finite W S]
    [TopologicalSpace W] [TopologicalSpace S]
    [Finite L] [IsLocalRing S] [IsNoetherianRing S]
    [IsTopologicalRing S] [CompactSpace S] [T2Space S]

theorem extended_core (M : FramedArtinCore433 (R := B) rW ψ β)
    {e : MvPowerSeries σ W →ₐ[W] B} (he : Topology.IsQuotientMap e)
    (hc : Continuous (algebraMap W S)) (hs : rS.comp (algebraMap W S) = i.comp rW)
    (sur : Function.Surjective rS) :
    let Q := extendedQuotient S (RingHom.ker e)
    ∃ hQ : IsLocalRing Q, letI := hQ;
      ∃ N : FramedArtinCore433 (R := Q) rS (transportChar S ψ) (transportRep i β),
        N.universal.val = transportRep (intoExtended S he.surjective) M.universal.val ∧
        N.residue.comp (intoExtended S he.surjective) = i.comp M.residue := by
  let Q := extendedQuotient S (RingHom.ker e)
  let v := actualTensor S he.surjective
  obtain ⟨rQ,hr,hb⟩ := tensor_residue v hs M.residueCoefficient
  obtain ⟨hQ,hno,hcom,had⟩ := completeQuotient rQ
  let : IsLocalRing Q := hQ
  have hsur : Function.Surjective rQ := by
    intro x
    obtain ⟨y,hy⟩ := sur x
    exact ⟨algebraMap S Q y,(DFunLike.congr_fun hr y).trans hy⟩
  have hk := ker_eq_maximalIdeal rQ hsur
  have ct := intoExtended_continuous he hc
  have rep : Represents.{u} (transportRep i β) (transportChar S ψ) rS rQ
      (transportRep (tensorIn v) M.universal.val) :=
    (core_represents M).base_change v hs hb hr ct (by
      intro A _ _ _ _ _ _ _ rA ha f hf
      exact continuous_adic_to_Artin_of_residue_square433 f.toRingHom had rQ rA hk ha hf)
  refine ⟨hQ,⟨hno,hcom,had,rQ,hk,hsur,hr,
    ⟨_,transport_continuous M.universal.property.1 ct,tensor_determinant v M.universal.property.2.1,
      tensor_reduction v hb M.universal.property.2.2⟩,?_⟩,rfl,hb⟩
  intro A _ _ _ _ _ _ rA hker surA ha ρ
  let : Finite A := finite_artinFramedTarget433 rA hker surA
  apply rep A rA hker surA ha ρ.val ρ.property.1 ρ.property.2.1
  rw [GeneralLinearGroup.map_id]
  exact ρ.property.2.2

#print axioms extended_core
end NewProof.Framed
