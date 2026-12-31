module

public import NewProof.SelmerEulerTwo
public import NewProof.MovingNumberBoundaries

@[expose] public section


/-!
# Reading scalar restrictions

For a trivial cyclic module, express the vanishing of a restriction
using ordinary scalar cochains. Changing the embedding by conjugation
does not affect this test.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer NewProof.Moving.Number
set_option maxHeartbeats 930000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

variable {G H R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommRing R]
    {A : Action R G} (tr : ∀ g m, A.act g m = m) (z : A.Z2)
    (l : H →* G) (hl : Continuous l)

include tr in
theorem restriction_vanish :
    A.res2 l hl (A.d1.range.mkQ z) = 0 ↔
      ∃ f : H → A.M, IsLocallyConstant f ∧
        ∀ g h, z.val (l g) (l h) = f h - f (g*h) + f g := by
  let B := A.restrict l hl
  constructor
  · intro he
    obtain ⟨f,hf⟩ := (Submodule.Quotient.mk_eq_zero B.d1.range).mp he
    refine ⟨f.val,f.property,fun g h => ?_⟩
    rw [← tr (l g) (f.val h)]
    exact (congrFun (congrFun (congrArg Subtype.val hf) g) h).symm
  · rintro ⟨f,lc,hf⟩
    apply (Submodule.Quotient.mk_eq_zero B.d1.range).mpr
    refine ⟨⟨f,lc⟩,Subtype.ext (funext fun g => funext fun h => ?_)⟩
    change A.act (l g) (f h) - f (g*h) + f g = z.val (l g) (l h)
    rw [tr,hf]

include tr in
theorem restriction_conj (r : H →* G) (hr : Continuous r) (t : G)
    (conj : ∀ g, r g * t = t * l g)
    (zero : A.res2 r hr (A.d1.range.mkQ z) = 0) :
    A.res2 l hl (A.d1.range.mkQ z) = 0 := by
  obtain ⟨f,lf,hf⟩ := (restriction_vanish tr z r hr).mp zero
  let a (g : H) := z.val t (l g) - z.val (r g) t
  have la : IsLocallyConstant a :=
    (z.property.1.comp_continuous (continuous_const.prodMk hl)).sub
      (z.property.1.comp_continuous (hr.prodMk continuous_const))
  apply (restriction_vanish tr z l hl).mpr
  refine ⟨fun g => f g + a g,lf.add la,fun g h => ?_⟩
  have e1 := z.property.2 t (l g) (l h)
  have e2 := z.property.2 (r g) t (l h)
  have e3 := z.property.2 (r g) (r h) t
  rw [tr,← map_mul] at e1
  rw [tr,conj] at e2
  rw [tr,conj h,← map_mul,hf] at e3
  dsimp only [a]
  rw [← add_sub_cancel_right (z.val (l g) (l h)) (z.val t (l (g*h))),← e1,
    ← add_sub_cancel_left (z.val (r g) t) (z.val (t * l g) (l h)),e2,
    ← add_sub_cancel_left (z.val (r h) t) (z.val (r g) (t * l h)),← e3]
  abel

variable {m : ℕ} (e : A.M ≃+ ZMod m) (χ : H →* (ZMod m)ˣ) (u : ∀ g, χ g = 1)

def readScalar (z : A.Z2) (l : H →* G) (e : A.M ≃+ ZMod m) (g h : H) : ZMod m :=
  e (z.val (l g) (l h))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
include hl in
theorem read_lc : IsLocallyConstant (Function.uncurry (readScalar z l e)) :=
  (z.property.1.comp_continuous (hl.prodMap hl)).comp e

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [TopologicalSpace H] in
include tr u in
theorem read_closed : Closed χ (readScalar z l e) := by
  intro g h a
  unfold readScalar
  have he := z.property.2 (l g) (l h) (l a)
  rw [tr,← map_mul,← map_mul] at he
  rw [u,Units.val_one,one_mul,← map_sub,← map_add,← map_sub,← map_zero e,e.injective.eq_iff,
    show z.val (l h) (l a) - z.val (l (g*h)) (l a) + z.val (l g) (l (h*a)) - z.val (l g) (l h)
      = (z.val (l h) (l a) + z.val (l g) (l (h*a))) -
        (z.val (l g) (l h) + z.val (l (g*h)) (l a)) from by abel,he,sub_self]

include tr hl u in
theorem read_boundary :
    A.res2 l hl (A.d1.range.mkQ z) = 0 ↔ Coboundary χ (readScalar z l e) := by
  rw [restriction_vanish tr]
  constructor
  · rintro ⟨f,lf,hf⟩
    refine ⟨e ∘ f,lf.comp e,fun g h => ?_⟩
    rw [readScalar,hf,map_add,map_sub,u,Units.val_one,one_mul]
    rfl
  · rintro ⟨f,lf,hf⟩
    refine ⟨e.symm ∘ f,lf.comp e.symm,fun g h => ?_⟩
    have h' := hf g h
    rw [readScalar,u,Units.val_one,one_mul] at h'
    rw [← e.injective.eq_iff,h',map_add,map_sub,Function.comp_apply,Function.comp_apply,
      Function.comp_apply,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]

#print axioms restriction_conj
#print axioms read_boundary
end GlobalProof.FF.Kummer
end
