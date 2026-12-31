module

public import Unconditional.GlobalDimension

@[expose] public section


/-!
# Effacing the second cohomology of a finite module

A simultaneous finite coinduced module suffices when H² is finite.
This construction concerns a single compact group, before localization.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R]
  [CompactSpace G]

theorem efface (A : Action R G) [Finite A.M] [Finite A.H2]
    {n : ℕ} (hk : ∀ x : A.M, n • x = 0) :
    ∃ (B : Action R G) (i : A.Hom B),
      Finite B.M ∧ (∀ x : B.M, n • x = 0) ∧ Function.Injective i.map ∧
      ∀ x, h2 i x = 0 := by
  let : TopologicalSpace A.H2 := ⊥
  let : DiscreteTopology A.H2 := ⟨rfl⟩
  choose z hz using A.d1.range.mkQ_surjective
  let f (g : G) (x : G × A.H2) := (z x.2).val g x.1
  have lc : IsLocallyConstant (Function.uncurry f) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    rintro ⟨a,b,x⟩
    have h : IsLocallyConstant (fun t : G × G × A.H2 => (z x).val t.1 t.2.1) :=
      (z x).property.1.comp_continuous (continuous_fst.prodMk continuous_snd.fst)
    have h' : IsLocallyConstant (fun t : G × G × A.H2 => t.2.2) :=
      (IsLocallyConstant.of_discrete (id : A.H2 → A.H2)).comp_continuous continuous_snd.snd
    filter_upwards [h.eventually_eq (a,b,x),h'.eventually_eq (a,b,x)] with ⟨a',b',x'⟩ e e'
    change x' = x at e'
    subst x'
    exact e
  obtain ⟨W,u,hu⟩ := window A f lc
  haveI := W.fin
  refine ⟨W.induced A,W.embed u,W.inducedFinite A,W.kill_induced A n hk,W.embed_inj u,?_⟩
  intro x
  have hx : class2 A (z x) = x := hz x
  rw [← hx,on_class2]
  let g (t : G) (a : W.X) := (z x).val (W.pick a) t
  have lg : IsLocallyConstant g := finite_pi fun a =>
    (z x).property.1.comp_continuous (continuous_const.prodMk continuous_id)
  let w : (W.induced A).C1 := ⟨g,lg⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨w,?_⟩
  apply Subtype.ext
  funext s t a
  change (z x).val (W.pick (W.point (W.pick a * s))) t - (z x).val (W.pick a) (s*t) +
    (z x).val (W.pick a) s = A.act (W.pick a) ((z x).val s t)
  have he : (z x).val (W.pick (W.point (W.pick a * s))) t = (z x).val (W.pick a * s) t :=
    hu _ (t,x)
  rw [he,sub_add_eq_add_sub,add_comm,(z x).property.2,add_sub_cancel_right]

#print axioms efface
end GlobalProof.FF.GlobalLong
end
