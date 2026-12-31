module

public import Unconditional.ShapiroTwo

@[expose] public section


/-!
# Restriction and conjugation in degree two

A local splitting restricts along any continuous homomorphism and
transports along an inner automorphism. This is stated for arbitrary
coefficients so it can be used before evaluation in Shapiro's map.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof.Selmer GlobalProof.FF.Shapiro GlobalProof.FF.GlobalLong
set_option maxHeartbeats 1100000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {G H U V R : Type} [Group G] [Group H] [Group U] [Group V]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace U] [TopologicalSpace V]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup U] [IsTopologicalGroup V]
    [CommRing R]

theorem restriction_zero (A : Action R G) (z : A.Z2) (l : U →* G) (hl : Continuous l) :
    A.res2 l hl (class2 A z) = 0 ↔
      ∃ b : U → A.M, IsLocallyConstant b ∧
        ∀ g h, z.val (l g) (l h) = A.act (l g) (b h) - b (g*h) + b g := by
  let B := A.restrict l hl
  constructor
  · intro he
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero B.d1.range).mp he
    exact ⟨b.val,b.property,fun g h =>
      (congrFun (congrFun (congrArg Subtype.val hb) g) h).symm⟩
  · rintro ⟨b,lc,hb⟩
    apply (Submodule.Quotient.mk_eq_zero B.d1.range).mpr
    exact ⟨⟨b,lc⟩,Subtype.ext (funext fun g => funext fun h => (hb g h).symm)⟩

theorem precompose (A : Action R G) (x : A.H2) (l : U →* G) (hl : Continuous l)
    (u : V →* U) (hu : Continuous u) (hx : A.res2 l hl x = 0) :
    A.res2 (l.comp u) (hl.comp hu) x = 0 := by
  obtain ⟨z,rfl⟩ := A.d1.range.mkQ_surjective x
  obtain ⟨b,lc,hb⟩ := (restriction_zero A z l hl).mp hx
  apply (restriction_zero A z (l.comp u) _).mpr
  refine ⟨b ∘ u,lc.comp_continuous hu,fun g h => ?_⟩
  simp only [Function.comp_apply,MonoidHom.comp_apply,map_mul,hb]

theorem conjugate_zero (A : Action R G) (x : A.H2)
    (l : U →* G) (hl : Continuous l) (r : U →* G) (hr : Continuous r)
    (t : G) (conj : ∀ g, r g * t = t * l g)
    (zero : A.res2 r hr x = 0) : A.res2 l hl x = 0 := by
  obtain ⟨z,rfl⟩ := A.d1.range.mkQ_surjective x
  obtain ⟨b,lb,hb⟩ := (restriction_zero A z r hr).mp zero
  let a (g : U) := z.val t (l g) - z.val (r g) t
  have la : IsLocallyConstant a :=
    (z.property.1.comp_continuous (continuous_const.prodMk hl)).sub
      (z.property.1.comp_continuous (hr.prodMk continuous_const))
  apply (restriction_zero A z l hl).mpr
  refine ⟨fun g => (A.act t).symm (b g + a g),(lb.add la).comp _,fun g h => ?_⟩
  have e1 := z.property.2 t (l g) (l h)
  have e2 := z.property.2 (r g) t (l h)
  have e3 := z.property.2 (r g) (r h) t
  rw [← map_mul] at e1
  rw [conj] at e2
  rw [conj h,← map_mul,hb] at e3
  apply (A.act t).injective
  rw [map_add,map_sub,← LinearEquiv.mul_apply,← map_mul,← conj,map_mul,LinearEquiv.mul_apply,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  dsimp only [a]
  rw [map_add,map_sub,eq_sub_of_add_eq e1.symm,eq_sub_of_add_eq' e2,
    eq_sub_of_add_eq' e3.symm]
  abel

theorem evaluate_zero (W : Cosets G H) (A : Action R H) (x : (W.ind A).H2)
    (l : U →* H) (hl : Continuous l)
    (hx : (W.ind A).res2 (W.i.comp l) (W.ci.comp hl) x = 0) :
    A.res2 l hl (W.take2 A x) = 0 := by
  obtain ⟨z,rfl⟩ := (W.ind A).d1.range.mkQ_surjective x
  obtain ⟨b,lc,hb⟩ := (restriction_zero _ z _ _).mp hx
  change A.res2 l hl (W.take2 A (class2 _ z)) = 0
  rw [W.on_two]
  apply (restriction_zero _ _ _ _).mpr
  refine ⟨fun g => b g W.o, lc.comp (fun t : (W.ind A).M => t W.o),fun g h => ?_⟩
  have he := congrFun (hb g h) W.o
  rw [Pi.add_apply,Pi.sub_apply,W.app,MonoidHom.comp_apply,W.sh_i,W.u_i] at he
  exact he

#print axioms conjugate_zero
#print axioms evaluate_zero
end GlobalProof.FF.Extension
end
