module

public import NewProof.FramedPullback

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Fixed-determinant Artin functors under extension of residue field

The universal property over the original residue field applies to the
smaller Artin ring. Factoring through it preserves uniqueness and the
literal matrix frame.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing

variable {W B k L G n : Type*} [CommRing W] [CommRing B] [Algebra W B] [Field k] [Field L]
    [Group G] [Fintype n] [DecidableEq n] [TopologicalSpace B] [TopologicalSpace G]

def RepresentsOn (β : G →* GL n k) (ψ : G →* Wˣ) (rB : B →+* k) (U : G →* GL n B)
    {A : Type*} [CommRing A] [Algebra W A] [TopologicalSpace A] (rA : A →+* L) (i : k →+* L) :
    Prop :=
  ∀ ρ : G →* GL n A, Continuous ρ →
    GeneralLinearGroup.det.comp ρ = (Units.map (algebraMap W A)).comp ψ →
    (GeneralLinearGroup.map rA).comp ρ = (GeneralLinearGroup.map i).comp β →
    ∃! f : B →ₐ[W] A, Continuous f ∧ rA.comp f.toRingHom = i.comp rB ∧
      (GeneralLinearGroup.map f.toRingHom).comp U = ρ

universe u

def Represents (β : G →* GL n k) (ψ : G →* Wˣ) (rW : W →+* k)
    (rB : B →+* k) (U : G →* GL n B) : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra W A]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] (rA : A →+* k),
    RingHom.ker rA = maximalIdeal A → Function.Surjective rA →
    rA.comp (algebraMap W A) = rW → RepresentsOn β ψ rB U rA (RingHom.id k)

variable {k₀ : Type u} [Field k₀] {β : G →* GL n k₀} {ψ : G →* Wˣ}
    {rW : W →+* k₀} {rB : B →+* k₀} {U : G →* GL n B}

theorem Represents.larger (h : Represents.{u} β ψ rW rB U)
    {A : Type u} [CommRing A] [IsLocalRing A] [Algebra W A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (rA : A →+* L) (i : k₀ →+* L) (hr : Function.Surjective rA)
    (hs : rA.comp (algebraMap W A) = i.comp rW) :
    RepresentsOn β ψ rB U rA i := by
  intro ρ hc hd hρ
  let D := smaller rA i
  let l := smaller.first rA i
  let d := smaller.second rA i
  let : Algebra W D := (smaller.pair rA i (algebraMap W A) rW hs).toAlgebra
  let : IsLocalRing D := smaller.local_ring rA i
  let : IsArtinianRing D := smaller.artinian rA i
  let : Finite D := Finite.of_injective l (smaller.injective rA i)
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let e : D →ₐ[W] A := ⟨l,fun _ => rfl⟩
  obtain ⟨σ,hσ,hσ'⟩ := smaller.lift_representation rA i ρ β hρ
  have cσ : Continuous σ :=
    continuous_of_discrete_injective (smaller.gl_injective rA i) (by
      change Continuous ((GeneralLinearGroup.map l).comp σ)
      rwa [show (GeneralLinearGroup.map l).comp σ = ρ from hσ])
  have hdσ : GeneralLinearGroup.det.comp σ = (Units.map (algebraMap W D)).comp ψ := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply smaller.injective rA i
    have he := DFunLike.congr_fun hd g
    rw [MonoidHom.comp_apply,← hσ,MonoidHom.comp_apply,GeneralLinearGroup.map_det] at he
    exact congrArg Units.val he
  have hsur : Function.Surjective d := smaller.surjective rA i hr
  have hred : (GeneralLinearGroup.map d).comp σ =
      (GeneralLinearGroup.map (RingHom.id k₀)).comp β := by
    rw [GeneralLinearGroup.map_id];exact hσ'
  obtain ⟨f,⟨cf,rf,ef⟩,uniq⟩ := h D d (ker_eq_maximalIdeal _ hsur) hsur rfl σ cσ hdσ hred
  refine ⟨e.comp f,⟨(show Continuous e from continuous_of_discreteTopology).comp cf,?_,?_⟩,?_⟩
  · apply RingHom.ext
    intro x
    exact (smaller.square rA i (f x)).trans (congrArg i (DFunLike.congr_fun rf x))
  · rw [← hσ,← ef]; rfl
  · rintro g ⟨cg,rg,eg⟩
    let t : B →ₐ[W] D := {
      toRingHom := smaller.pair rA i g.toRingHom rB rg
      commutes' := fun x => smaller.injective rA i (g.commutes x)
    }
    have ct : Continuous t :=
      continuous_of_discrete_injective (smaller.injective rA i) cg
    have et : (GeneralLinearGroup.map t.toRingHom).comp U = σ := by
      apply MonoidHom.ext
      intro x
      apply smaller.gl_injective rA i
      exact (DFunLike.congr_fun eg x).trans (DFunLike.congr_fun hσ x).symm
    have he := uniq t ⟨ct,rfl,et⟩
    rw [← he]; rfl

#print axioms Represents.larger
end NewProof.Framed
