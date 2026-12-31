module

public import NewProof.SelmerJoint
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Degree zero and one for discrete coefficients

For a discrete target continuous cochains are locally constant maps.
These definitions retain ordinary invariants even at a real place.
-/

noncomputable section
namespace NewProof.Selmer

structure Action (R G : Type) [CommRing R] [Group G] [TopologicalSpace G] where
  M : ModuleCat.{0} R
  act : G →* (M ≃ₗ[R] M)
  lc : ∀ x, IsLocallyConstant (fun g => act g x)

namespace Action
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]

variable (A : Action R G)

/-- Continuous crossed homomorphisms with the specified action. -/
def cycles : Submodule R (G → A.M) where
  carrier := {f | IsLocallyConstant f ∧ ∀ g h, f (g*h) = f g + A.act g (f h)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨hf.1.add hg.1, ?_⟩
    intro x y
    rw [Pi.add_apply, hf.2, hg.2, Pi.add_apply, Pi.add_apply, map_add]
    abel
  smul_mem' := by
    intro r f hf
    refine ⟨hf.1.comp (fun x => r • x), ?_⟩
    intro x y
    rw [Pi.smul_apply, hf.2, Pi.smul_apply, Pi.smul_apply, smul_add, map_smul]

/-- The actual principal crossed homomorphism. -/
def d : A.M →ₗ[R] A.cycles where
  toFun x := ⟨fun g => A.act g x - x, (A.lc x).sub (IsLocallyConstant.const x), fun g h => by
    dsimp only
    rw [map_mul, map_sub]
    change A.act g (A.act h x) - x = _
    abel⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext g
    change A.act g (x+y) - (x+y) = (A.act g x - x) + (A.act g y - y)
    rw [map_add]
    abel
  map_smul' := by
    intro r x
    apply Subtype.ext
    funext g
    change A.act g (r • x) - r • x = r • (A.act g x - x)
    rw [map_smul, smul_sub]

abbrev H0 := A.d.ker
abbrev H1 := A.cycles ⧸ A.d.range
abbrev cl : A.cycles →ₗ[R] A.H1 := A.d.range.mkQ

theorem invariant_iff (x : A.M) : x ∈ A.H0 ↔ ∀ g, A.act g x = x := by
  change A.d x = 0 ↔ _
  rw [Subtype.ext_iff, funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

theorem zero_iff (f : A.cycles) :
    A.cl f = 0 ↔ ∃ x, ∀ g, A.act g x - x = f.val g := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero A.d.range).mp h
    exact ⟨x,fun g => congrFun (congrArg Subtype.val hx) g⟩
  · rintro ⟨x,hx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, Subtype.ext (funext hx)⟩

theorem cl_d (x : A.M) : A.cl (A.d x) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩

/-- At any element acting trivially, evaluation is already defined
on H¹ and is linear over the original coefficient ring. -/
def eval (g : G) (trivial : ∀ x, A.act g x = x) : A.H1 →ₗ[R] A.M :=
  A.d.range.liftQ ((LinearMap.proj g).comp A.cycles.subtype) (by
    rintro _ ⟨x,rfl⟩
    exact sub_eq_zero.mpr (trivial x))

theorem eval_cl (g : G) (trivial : ∀ x, A.act g x = x) (f : A.cycles) :
    A.eval g trivial (A.cl f) = f.val g := rfl

variable (B : Action R G)

structure Hom where
  map : A.M →ₗ[R] B.M
  equiv : ∀ g x, map (A.act g x) = B.act g (map x)

namespace Hom
variable {A B} {C : Action R G} (u : A.Hom B)

def z : A.cycles →ₗ[R] B.cycles where
  toFun f := ⟨u.map ∘ f.val, f.property.1.comp u.map, fun g h => by
    simp only [Function.comp_apply, f.property.2, map_add, u.equiv]⟩
  map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add u.map _ _)
  map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul u.map _ _)

lemma zd (x : A.M) : u.z (A.d x) = B.d (u.map x) := by
  apply Subtype.ext
  funext g
  change u.map (A.act g x - x) = B.act g (u.map x) - u.map x
  rw [map_sub, u.equiv]

def h0 : A.H0 →ₗ[R] B.H0 :=
  u.map.restrict (by
    intro x hx
    rw [B.invariant_iff]
    intro g
    rw [← u.equiv, (A.invariant_iff x).mp hx g])

def h1 : A.H1 →ₗ[R] B.H1 :=
  A.d.range.mapQ B.d.range u.z (by
    rintro _ ⟨x,rfl⟩
    exact ⟨u.map x,(u.zd x).symm⟩)

lemma on_class (f : A.cycles) : u.h1 (A.cl f) = B.cl (u.z f) := rfl

lemma z_injective (hinj : Function.Injective u.map) : Function.Injective u.z := by
  intro f g h
  exact Subtype.ext (funext fun x => hinj (congrFun (congrArg Subtype.val h) x))

lemma h0_injective (hinj : Function.Injective u.map) : Function.Injective u.h0 := by
  intro f g h
  exact Subtype.ext (hinj (congrArg Subtype.val h))

lemma h1_composite (v : B.Hom A) (r : R) (composite : ∀ x, v.map (u.map x) = r • x) :
    v.h1.comp u.h1 = LinearMap.lsmul R A.H1 r := by
  apply LinearMap.ext
  intro c
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective c
  change A.cl (v.z (u.z f)) = r • A.cl f
  rw [← map_smul]
  exact congrArg A.cl (Subtype.ext (funext fun x => composite (f.val x)))
end Hom
end Action

#print axioms Action.eval
#print axioms Action.Hom.h1
#print axioms Action.Hom.h1_composite
end NewProof.Selmer
