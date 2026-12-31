module

public import NewProof.FramedRead
public import NewProof.FramedExtended
public import NewProof.FramedParameters
public import Mathlib.RingTheory.LocalRing.Quotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The converse on the original framed coordinates

A lift into a larger residue field is tested on all its Artin
reductions, using the pullback over the original residue field.
The density argument for series follows FramedArtinPowerSeriesEvaluations433.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

variable {W B k O G n σ : Type} [CommRing W] [UniformSpace W]
    [CommRing B] [Algebra W B] [TopologicalSpace B] [Field k]
    [CommRing O] [IsLocalRing O] [UniformSpace O] [IsTopologicalRing O]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] {T : Finset G}
    {β : G →* GL n k} {ψ : G →* Wˣ} {ρ : G →* GL n O}
    {rW : W →+* k} {rB : B →+* k} {U : G →* GL n B} {inc : W →+* O}
    {j : k →+* ResidueField O}

theorem series_ext {A : Type} [CommRing A] [TopologicalSpace A] [T2Space A]
    {f g : MvPowerSeries σ W →+* A} (cf : Continuous f) (cg : Continuous g)
    (hc : ∀ x : W, f (C x) = g (C x)) (hx : ∀ i : σ, f (X i) = g (X i)) :
    f = g := by
  let v := MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := W)
  have he : f.comp v = g.comp v := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change f ((MvPolynomial.C x : MvPolynomial σ W) : MvPowerSeries σ W) =
        g ((MvPolynomial.C x : MvPolynomial σ W) : MvPowerSeries σ W)
      rw [MvPolynomial.coe_C,hc]
    · intro i
      change f ((MvPolynomial.X i : MvPolynomial σ W) : MvPowerSeries σ W) =
        g ((MvPolynomial.X i : MvPolynomial σ W) : MvPowerSeries σ W)
      rw [MvPolynomial.coe_X,hx]
  exact DFunLike.ext' ((WithPiTopology.denseRange_toMvPowerSeries (σ := σ) (R := W)).equalizer
    cf cg (funext fun f => DFunLike.congr_fun he f))

variable [IsTopologicalRing W] [IsUniformAddGroup W] [IsUniformAddGroup O]
    [IsLinearTopology O O] [CompleteSpace O] [T2Space O]
    {ev : MvPowerSeries (Coord T n) W →ₐ[W] B} {c : Coord T n → W} {a : Coord T n → O}

theorem actual_mod {A : Type} [CommRing A] [IsLocalRing A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (rep : Represents.{0} β ψ rW rB U) (cev : Continuous ev)
    (entry : ∀ v, matEntry U v = ev (affineEntry c v))
    (hinc : Continuous inc) (hs : (residue O).comp inc = j.comp rW)
    (hρ : Lifts β j ((Units.map inc.toMonoidHom).comp ψ) ρ)
    (ha : HasEval a) (hm : ∀ v, matEntry ρ v = a v + inc (c v))
    (q : O →+* A) (cq : Continuous q) (rA : A →+* ResidueField O)
    (hq : rA.comp q = residue O) (sr : Function.Surjective rA)
    {f : MvPowerSeries (Coord T n) W} (hf : ev f = 0) :
    q (eval₂ inc a f) = 0 := by
  let : Algebra W A := (q.comp inc).toAlgebra
  have hA : rA.comp (algebraMap W A) = j.comp rW := by
    change (rA.comp q).comp inc = _
    rw [hq,hs]
  have hd : GeneralLinearGroup.det.comp (transportRep q ρ) =
      (Units.map (algebraMap W A)).comp ψ := by
    apply MonoidHom.ext
    intro g
    rw [MonoidHom.comp_apply,transportRep,MonoidHom.comp_apply,GeneralLinearGroup.map_det]
    exact congrArg (Units.map q.toMonoidHom) (DFunLike.congr_fun hρ.2.1 g)
  have hr : transportRep rA (transportRep q ρ) = transportRep j β := by
    change transportRep (rA.comp q) ρ = _
    rw [hq]; exact hρ.2.2
  obtain ⟨t,⟨ct,_,et⟩,_⟩ := rep.larger rA j sr hA (transportRep q ρ)
    (transport_continuous hρ.1 cq) hd hr
  have hc (x : W) : t (ev (C x)) = q (inc x) :=
    (congrArg t (ev.commutes x)).trans (t.commutes x)
  have eq : t.toRingHom.comp ev.toRingHom = q.comp (eval₂Hom hinc ha) := by
    have cH : Continuous (eval₂Hom hinc ha) := by
      rw [coe_eval₂Hom]; exact continuous_eval₂ hinc ha
    apply series_ext (ct.comp cev) (cq.comp cH)
    · intro x
      rw [RingHom.comp_apply q,coe_eval₂Hom]
      change t (ev (C x)) = q (eval₂ inc a (C x))
      rw [hc,eval₂_C]
    · intro i
      rw [RingHom.comp_apply q,coe_eval₂Hom]
      change t (ev (X i)) = q (eval₂ inc a (X i))
      rw [eval₂_X]
      have ht : t (matEntry U i) = q (matEntry ρ i) :=
        congrArg (fun σ => matEntry σ i) et
      rw [entry,affineEntry,map_add,map_add,hc,hm,map_add,add_comm (q (a i))] at ht
      exact add_left_cancel ht
  have he := DFunLike.congr_fun eq f
  rw [RingHom.comp_apply,RingHom.comp_apply,coe_eval₂Hom] at he
  change t (ev f) = q (eval₂ inc a f) at he
  rw [← he,hf,map_zero]

#print axioms actual_mod
end NewProof.Framed
