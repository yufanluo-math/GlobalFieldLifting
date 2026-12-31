module

public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuous cochain descent through a quotient by inertia

Right invariance in each coordinate characterizes the pullback from
the quotient. The product maps are quotient maps because the group
projection is open.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Topology
variable {G P B Q T : Type} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
    {X : Sites G P B} {S : Finset P} {π : G →* Q} {m : ℕ}

structure ByInertia (X : Sites G P B) (S : Finset P) (π : G →* Q) : Prop where
  quotient : IsQuotientMap (π : G → Q)
  isOpen : IsOpenMap (π : G → Q)
  inertia : X.Supported S π
  equal : ∀ {T : Type} {f : G → T}, IsLocallyConstant f → Supported₁ X S f →
    ∀ {g h : G}, π g = π h → f g = f h

omit [Group G] [Group Q] in
theorem descend {π : G → Q} (hq : IsQuotientMap π) {f : G → T} (hf : IsLocallyConstant f)
    (he : ∀ x y, π x = π y → f x = f y) : ∃ d : Q → T, IsLocallyConstant d ∧ ∀ x, f x = d (π x) := by
  let d := f ∘ Function.surjInv hq.surjective
  have h (x : G) : f x = d (π x) := he x _ (Function.surjInv_eq hq.surjective _).symm
  refine ⟨d,?_,h⟩
  intro U
  apply hq.isCoinducing.isOpen_preimage.mp
  rw [← Set.preimage_comp,show d ∘ π = f from (funext h).symm]
  exact hf U

namespace ByInertia
variable (H : ByInertia X S π)

include H in
theorem supported₁ {f : G → T} :
    IsLocallyConstant f ∧ Supported₁ X S f ↔
      ∃ d : Q → T, IsLocallyConstant d ∧ ∀ x, f x = d (π x) := by
  constructor
  · rintro ⟨lc,hs⟩
    exact descend H.quotient lc (fun _ _ => H.equal lc hs)
  · rintro ⟨d,hd,h⟩
    rw [show f = d ∘ π from funext h]
    refine ⟨hd.comp_continuous H.quotient.continuous,?_⟩
    intro r hr g hg x
    rw [Function.comp_apply,map_mul,H.inertia r hr g hg,mul_one]
    rfl

include H in
theorem supported₂ {f : G → G → T} :
    IsLocallyConstant (Function.uncurry f) ∧ Supported₂ X S f ↔
      ∃ d : Q → Q → T, IsLocallyConstant (Function.uncurry d) ∧ ∀ x y, f x y = d (π x) (π y) := by
  have q := (H.isOpen.prodMap H.isOpen).isQuotientMap
    (H.quotient.continuous.prodMap H.quotient.continuous)
    (H.quotient.surjective.prodMap H.quotient.surjective)
  constructor
  · rintro ⟨lc,hs⟩
    suffices ∃ d : Q × Q → T, IsLocallyConstant d ∧ ∀ x : G × G,
        f x.1 x.2 = d (π x.1,π x.2) by
      obtain ⟨d,hd,h⟩ := this
      exact ⟨Function.curry d,hd,fun x y => h (x,y)⟩
    apply descend q lc
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    have a : IsLocallyConstant (fun s => f s y) :=
      lc.comp_continuous (continuous_id.prodMk continuous_const)
    have b : IsLocallyConstant (fun s => f u s) :=
      lc.comp_continuous (continuous_const.prodMk continuous_id)
    exact (H.equal a (fun r hr t ht w => (hs r hr t ht w y).1) e).trans
      (H.equal b (fun r hr t ht w => (hs r hr t ht u w).2) g)
  · rintro ⟨d,hd,h⟩
    have e : Function.uncurry f = Function.uncurry d ∘ Prod.map π π := funext fun x => h x.1 x.2
    refine ⟨e ▸ hd.comp_continuous q.continuous,?_⟩
    intro r hr g hg x y
    simp only [h,map_mul,H.inertia r hr g hg,mul_one,and_self]

include H in
theorem supported₃ {f : Scalar₃ G m} :
    Continuous₃ f ∧ Supported₃ X S f ↔
      ∃ d : Scalar₃ Q m, Continuous₃ d ∧ ∀ x y z, f x y z = d (π x) (π y) (π z) := by
  have co := H.quotient.continuous
  have su := H.quotient.surjective
  have q := (H.isOpen.prodMap (H.isOpen.prodMap H.isOpen)).isQuotientMap
    (co.prodMap (co.prodMap co)) (su.prodMap (su.prodMap su))
  constructor
  · rintro ⟨lc,hs⟩
    suffices ∃ d : Q × Q × Q → ZMod m, IsLocallyConstant d ∧ ∀ x : G × G × G,
        f x.1 x.2.1 x.2.2 = d (π x.1,π x.2.1,π x.2.2) by
      obtain ⟨d,hd,h⟩ := this
      exact ⟨fun x y z => d (x,y,z),hd,fun x y z => h (x,y,z)⟩
    apply descend q lc
    rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
    obtain ⟨e,g⟩ := Prod.mk.inj h
    obtain ⟨g,k⟩ := Prod.mk.inj g
    have a : IsLocallyConstant (fun s => f s y z) :=
      lc.comp_continuous (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have b : IsLocallyConstant (fun s => f u s z) :=
      lc.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have c : IsLocallyConstant (fun s => f u v s) :=
      lc.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (H.equal a (fun r hr t ht l => (hs r hr t ht l y z).1) e).trans
      ((H.equal b (fun r hr t ht l => (hs r hr t ht u l z).2.1) g).trans
        (H.equal c (fun r hr t ht l => (hs r hr t ht u v l).2.2) k))
  · rintro ⟨d,hd,h⟩
    rw [show f = (fun x y z => d (π x) (π y) (π z)) from funext fun x =>
      funext fun y => funext (h x y)]
    refine ⟨hd.comp_continuous q.continuous,?_⟩
    intro r hr g hg x y z
    simp only [map_mul,H.inertia r hr g hg,mul_one,and_self]

#print axioms supported₁
#print axioms supported₂
#print axioms supported₃
end ByInertia
end NewProof.Temporary.PT
end
