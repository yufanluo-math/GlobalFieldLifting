module

public import NewProof.MovingNumberStabilizer
public import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite group extension of a normalized scalar two-cocycle. -/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 290000
variable {G : Type} [Group G] {m : ℕ} {ε : G →* (ZMod m)ˣ} {c : G → G → ZMod m}


structure Normalized (ε : G →* (ZMod m)ˣ) (c : G → G → ZMod m) : Prop where
  left : ∀ x, c 1 x = 0
  right : ∀ x, c x 1 = 0
  assoc : ∀ x y z, c x y + c (x*y) z = (ε x).val * c y z + c x (y*z)

structure Extension (h : Normalized ε c) where
  base : G
  coord : ZMod m

namespace Extension
variable {h : Normalized ε c}

@[ext] theorem ext {x y : Extension h} (e : x.base = y.base) (a : x.coord = y.coord) : x = y := by
  cases x
  cases y
  congr

instance [NeZero m] [Finite G] : Finite (Extension h) :=
  Finite.of_injective (fun x : Extension h => (x.base,x.coord))
    (fun _ _ e => ext (congrArg Prod.fst e) (congrArg Prod.snd e))

instance : One (Extension h) := ⟨⟨1,0⟩⟩
instance : Mul (Extension h) :=
  ⟨fun x y => ⟨x.base * y.base,x.coord + (ε x.base).val * y.coord + c x.base y.base⟩⟩
instance : Inv (Extension h) :=
  ⟨fun x => ⟨x.base⁻¹,-((ε x.base⁻¹).val * x.coord) - c x.base⁻¹ x.base⟩⟩

instance : Group (Extension h) := Group.ofLeftAxioms
  (fun x y z => ext (mul_assoc _ _ _) (by
    change x.coord + (ε x.base).val * y.coord + c x.base y.base +
      (ε (x.base*y.base)).val * z.coord + c (x.base*y.base) z.base =
      x.coord + (ε x.base).val * (y.coord + (ε y.base).val * z.coord + c y.base z.base) +
        c x.base (y.base*z.base)
    rw [map_mul,Units.val_mul,mul_add,mul_add,← mul_assoc]
    have eq := h.assoc x.base y.base z.base
    rw [show c (x.base*y.base) z.base =
      (ε x.base).val * c y.base z.base + c x.base (y.base*z.base) - c x.base y.base
      from eq_sub_iff_add_eq.mpr ((add_comm _ _).trans eq)]
    abel))
  (fun x => ext (one_mul _) (by
    change 0 + (ε 1).val * x.coord + c 1 x.base = x.coord
    rw [map_one,Units.val_one,one_mul,h.left,zero_add,add_zero]))
  (fun x => ext (inv_mul_cancel _) (by
    change -((ε x.base⁻¹).val * x.coord) - c x.base⁻¹ x.base +
      (ε x.base⁻¹).val * x.coord + c x.base⁻¹ x.base = 0
    abel))

def proj (h : Normalized ε c) : Extension h →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

end Extension

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem descend (he : IsLocallyConstant ε) (hc : IsLocallyConstant (Function.uncurry c))
    (h : Normalized ε c) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q) (e : Q →* (ZMod m)ˣ)
      (d : Q → Q → ZMod m), IsLocallyConstant f ∧ Normalized e d ∧
        (∀ x, e (f x) = ε x) ∧ (∀ x y, d (f x) (f y) = c x y) ∧
        (∀ x ∈ stabilizer ε c, f x = 1) := by
  let N := stabilizer ε c
  let Q := G ⧸ N
  let f : G →* Q := QuotientGroup.mk' N
  have onto : Function.Surjective f := QuotientGroup.mk'_surjective _
  have lc : IsLocallyConstant f := stabilizer_lc he hc
  have : Finite Q := Set.finite_univ_iff.mp (onto.range_eq ▸ lc.range_finite)
  let e : Q →* (ZMod m)ˣ := QuotientGroup.lift N ε fun _ hx => hx.1
  obtain ⟨s,hs⟩ := onto.hasRightInverse
  let d := fun x y : Q => c (s x) (s y)
  have read (x y : G) : d (f x) (f y) = c x y := by
    have a : x⁻¹ * s (f x) ∈ N := QuotientGroup.eq.mp (hs (f x)).symm
    have b : y⁻¹ * s (f y) ∈ N := QuotientGroup.eq.mp (hs (f y)).symm
    exact (show c (s (f x)) (s (f y)) = c x (s (f y)) by
      simpa using (a.2 x 1 (s (f y))).1).trans (by simpa using (b.2 y 1 x).2)
  refine ⟨Q,inferInstance,this,f,e,d,lc,?_,fun _ => rfl,read,fun _ hx =>
    QuotientGroup.eq_one_iff _ |>.mpr hx⟩
  constructor
  · intro x
    obtain ⟨u,rfl⟩ := onto x
    rw [← map_one f,read,h.left]
  · intro x
    obtain ⟨u,rfl⟩ := onto x
    rw [← map_one f,read,h.right]
  · intro x y z
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    obtain ⟨d',rfl⟩ := onto z
    rw [← map_mul,← map_mul,read,read,read,read]
    exact h.assoc a b d'

#print axioms descend
end NewProof.Moving.Number
