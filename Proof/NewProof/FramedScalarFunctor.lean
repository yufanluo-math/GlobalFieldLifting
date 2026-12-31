module

public import NewProof.FramedScalarMap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar extension of framed representability

The proof permits an enlarged residue field. Both directions preserve
the original universal matrices, the reduction and the determinant.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing
open scoped TensorProduct

universe u
variable {W S B C k L G n : Type u} [CommRing W] [CommRing S] [CommRing B] [CommRing C]
    [Field k] [Field L] [Group G] [Fintype n] [DecidableEq n]
    [Algebra W S] [Algebra W B] [Algebra S C]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace C]
    {β : G →* GL n k} {ψ : G →* Wˣ} {U : G →* GL n B}
    {rW : W →+* k} {rS : S →+* L} {rB : B →+* k} {rC : C →+* L}
    {i : k →+* L}

def transportChar (S : Type u) [CommRing S] [Algebra W S] (ψ : G →* Wˣ) :=
  (Units.map (algebraMap W S).toMonoidHom).comp ψ

def transportRep {D T : Type*} [CommRing D] [CommRing T] (f : D →+* T) (ρ : G →* GL n D) :=
  (GeneralLinearGroup.map f).comp ρ

omit [TopologicalSpace B] [TopologicalSpace C] in
theorem tensor_residue (e : S ⊗[W] B ≃ₐ[S] C)
    (hs : rS.comp (algebraMap W S) = i.comp rW)
    (hb : rB.comp (algebraMap W B) = rW) :
    ∃ rC : C →+* L, rC.comp (algebraMap S C) = rS ∧ rC.comp (tensorIn e) = i.comp rB := by
  let : Algebra S L := rS.toAlgebra
  let : Algebra W L := (rS.comp (algebraMap W S)).toAlgebra
  let : IsScalarTower W S L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : B →ₐ[W] L := {
    toRingHom := i.comp rB
    commutes' := fun a =>
      (congrArg i (DFunLike.congr_fun hb a)).trans (DFunLike.congr_fun hs a).symm
  }
  exact ⟨(tensorExtend e f).toRingHom,
    RingHom.ext fun a => (tensorExtend e f).commutes a,
    RingHom.ext fun b => tensorExtend_apply e f b⟩

omit [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace C] in
theorem tensor_determinant (e : S ⊗[W] B ≃ₐ[S] C)
    (hd : GeneralLinearGroup.det.comp U = transportChar B ψ) :
    GeneralLinearGroup.det.comp (transportRep (tensorIn e) U) =
      transportChar C (transportChar S ψ) := by
  apply MonoidHom.ext
  intro g
  change GeneralLinearGroup.det (GeneralLinearGroup.map _ (U g)) = _
  rw [GeneralLinearGroup.map_det,show GeneralLinearGroup.det (U g) = _ from DFunLike.congr_fun hd g]
  exact Units.ext (tensorIn_base e (ψ g).val)

omit [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace C] in
theorem tensor_reduction (e : S ⊗[W] B ≃ₐ[S] C)
    (hc : rC.comp (tensorIn e) = i.comp rB)
    (hu : (GeneralLinearGroup.map rB).comp U = β) :
    (GeneralLinearGroup.map rC).comp (transportRep (tensorIn e) U) = transportRep i β := by
  unfold transportRep
  rw [← MonoidHom.comp_assoc,← GeneralLinearGroup.map_comp,hc,
    GeneralLinearGroup.map_comp,MonoidHom.comp_assoc,hu]

theorem Represents.base_change (h : Represents.{u} β ψ rW rB U)
    (e : S ⊗[W] B ≃ₐ[S] C) (hs : rS.comp (algebraMap W S) = i.comp rW)
    (hc : rC.comp (tensorIn e) = i.comp rB) (hr : rC.comp (algebraMap S C) = rS)
    (ce : Continuous (tensorIn e))
    (hcont : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra S A]
      [TopologicalSpace A] [DiscreteTopology A] [Finite A] (rA : A →+* L),
      RingHom.ker rA = maximalIdeal A → ∀ f : C →ₐ[S] A,
      rA.comp f.toRingHom = rC → Continuous f) :
    Represents.{u} (transportRep i β) (transportChar S ψ) rS rC (transportRep (tensorIn e) U) := by
  intro A _ _ _ _ _ _ _ rA hk ha hA ρ cρ hd hρ
  let : Algebra W A := ((algebraMap S A).comp (algebraMap W S)).toAlgebra
  let : IsScalarTower W S A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hs' : rA.comp (algebraMap W A) = i.comp rW := by
    rw [IsScalarTower.algebraMap_eq W S A,← RingHom.comp_assoc,hA,hs]
  have hd' : GeneralLinearGroup.det.comp ρ = (Units.map (algebraMap W A)).comp ψ := hd
  have hρ' : (GeneralLinearGroup.map rA).comp ρ = transportRep i β := by
    rw [GeneralLinearGroup.map_id] at hρ
    exact hρ
  obtain ⟨f,⟨_,hf,hf'⟩,hu⟩ := h.larger rA i ha hs' ρ cρ hd' hρ'
  let g := tensorExtend e f
  have hg : rA.comp g.toRingHom = rC := by
    apply tensorIn_ext e
    · intro s
      change rA (g (algebraMap S C s)) = _
      rw [g.commutes]
      exact (DFunLike.congr_fun hA s).trans (DFunLike.congr_fun hr s).symm
    · intro b
      change rA (tensorExtend e f (tensorIn e b)) = _
      rw [tensorExtend_apply]
      exact (DFunLike.congr_fun hf b).trans (DFunLike.congr_fun hc b).symm
  have hgu : (GeneralLinearGroup.map g.toRingHom).comp (transportRep (tensorIn e) U) = ρ := by
    have he : g.toRingHom.comp (tensorIn e) = f.toRingHom :=
      RingHom.ext fun b => tensorExtend_apply e f b
    rw [transportRep,← MonoidHom.comp_assoc,← GeneralLinearGroup.map_comp,he,hf']
  refine ⟨g,⟨hcont A rA hk g hg,hg,hgu⟩,?_⟩
  rintro t ⟨ct,rt,et⟩
  apply tensorRestrict_injective e
  rw [show tensorRestrict e g = f from tensorRestrict_extend e f]
  apply hu
  refine ⟨ct.comp ce,?_,?_⟩
  · change rA.comp (t.toRingHom.comp (tensorIn e)) = i.comp rB
    rw [← RingHom.comp_assoc,show rA.comp t.toRingHom = rC from rt,hc]
  · rw [transportRep,← MonoidHom.comp_assoc,← GeneralLinearGroup.map_comp] at et
    exact et

#print axioms Represents.base_change
end NewProof.Framed
