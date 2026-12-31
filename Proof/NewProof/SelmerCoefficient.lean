module

public import NewProof.SelmerCohomology
public import Mathlib.Algebra.Exact.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Coefficient connecting maps for continuous H¹

The proof constructs the maps and the exact segment by lifting single
coefficient vectors and continuous cocycles. No cohomology exactness
or naturality statement is required as input.
-/

noncomputable section
namespace NewProof.Selmer.Action

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {A B C : Action R G}

structure Exact (i : A.Hom B) (r : B.Hom C) : Prop where
  inj : Function.Injective i.map
  onto : Function.Surjective r.map
  exact : Function.Exact i.map r.map

namespace Exact
variable {i : A.Hom B} {r : B.Hom C} (h : Exact i r)

include h

lemma zero (x : A.M) : r.map (i.map x) = 0 := (h.exact _).mpr ⟨x,rfl⟩

lemma zero_z (f : A.cycles) : r.z (i.z f) = 0 :=
  Subtype.ext (funext fun g => h.zero (f.val g))

/-- A pointwise preimage through an injective coefficient map is still
a continuous cocycle. -/
theorem exact_z : Function.Exact i.z r.z := by
  intro f
  constructor
  · intro hf
    have pre (g : G) : ∃ x, i.map x = f.val g :=
      (h.exact _).mp (congrFun (congrArg Subtype.val hf) g)
    choose a ha using pre
    have lc : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      filter_upwards [f.property.1.eventually_eq g] with x hx
      exact h.inj ((ha x).trans (hx.trans (ha g).symm))
    have crossed (g t : G) : a (g*t) = a g + A.act g (a t) := by
      apply h.inj
      rw [ha, map_add, i.equiv, ha, ha, f.property.2]
    exact ⟨⟨a,lc,crossed⟩,Subtype.ext (funext ha)⟩
  · rintro ⟨u,rfl⟩
    exact h.zero_z u

theorem exact_h0 : Function.Exact i.h0 r.h0 := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (h.exact y.val).mp (congrArg Subtype.val hy)
    have inv : x ∈ A.H0 := by
      rw [A.invariant_iff]
      intro g
      apply h.inj
      rw [i.equiv, hx, (B.invariant_iff y.val).mp y.property]
    exact ⟨⟨x,inv⟩,Subtype.ext hx⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (h.zero x.val)

lemma lift (c : C.H0) :
    ∃ y : B.M, r.map y = c.val ∧ ∃ f : A.cycles, i.z f = B.d y := by
  obtain ⟨y,hy⟩ := h.onto c.val
  refine ⟨y, hy, (h.exact_z _).mp ?_⟩
  rw [r.zd, hy]
  exact c.property

/-- Independence of a lift of the invariant coefficient. -/
lemma independent {y y' : B.M} {f f' : A.cycles}
    (same : r.map y = r.map y') (e : i.z f = B.d y) (e' : i.z f' = B.d y') :
    A.cl f = A.cl f' := by
  obtain ⟨x,hx⟩ := (h.exact (y-y')).mp (by rw [map_sub,same,sub_self])
  have eq : f-f' = A.d x := by
    apply i.z_injective h.inj
    rw [map_sub, e, e', i.zd, hx, map_sub]
  rw [← sub_eq_zero, ← map_sub, eq, A.cl_d]

def chosenClass (c : C.H0) : A.H1 :=
  A.cl (h.lift c).choose_spec.2.choose

lemma read (c : C.H0) {y : B.M} {f : A.cycles} (hy : r.map y = c.val)
    (hf : i.z f = B.d y) : h.chosenClass c = A.cl f :=
  h.independent ((h.lift c).choose_spec.1.trans hy.symm) (h.lift c).choose_spec.2.choose_spec hf

/-- The connecting map H⁰(C) → H¹(A). -/
def connecting : C.H0 →ₗ[R] A.H1 where
  toFun := h.chosenClass
  map_add' := by
    intro c c'
    obtain ⟨y,hy,f,hf⟩ := h.lift c
    obtain ⟨y',hy',f',hf'⟩ := h.lift c'
    rw [h.read c hy hf, h.read c' hy' hf', ← map_add]
    exact h.read _ (y := y+y') (by rw [map_add,hy,hy']; rfl)
      (by rw [map_add,hf,hf',map_add])
  map_smul' := by
    intro a c
    obtain ⟨y,hy,f,hf⟩ := h.lift c
    change h.chosenClass (a • c) = a • h.chosenClass c
    rw [h.read c hy hf, ← map_smul]
    exact h.read _ (y := a • y) (by rw [map_smul,hy]; rfl) (by rw [map_smul,hf,map_smul])

lemma connecting_of_lift (c : C.H0) {y : B.M} {f : A.cycles}
    (hy : r.map y = c.val) (hf : i.z f = B.d y) :
    h.connecting c = A.cl f := h.read c hy hf

theorem exact_red_connecting : Function.Exact r.h0 h.connecting := by
  intro c
  constructor
  · intro hc
    obtain ⟨y,hy,f,hf⟩ := h.lift c
    rw [h.connecting_of_lift c hy hf] at hc
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero A.d.range).mp hc
    have inv : y - i.map x ∈ B.H0 := by
      change B.d (y - i.map x) = 0
      rw [map_sub, ← i.zd, hx, hf, sub_self]
    refine ⟨⟨y-i.map x,inv⟩, Subtype.ext ?_⟩
    change r.map (y-i.map x) = c.val
    rw [map_sub,hy,h.zero,sub_zero]
  · rintro ⟨y,rfl⟩
    rw [h.connecting_of_lift _ (y := y.val) (f := 0) rfl
      (by rw [map_zero]; exact (show B.d y.val = 0 from y.property).symm), map_zero]

theorem exact_connecting_inc : Function.Exact h.connecting i.h1 := by
  intro x
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero B.d.range).mp hx
    have inv : r.map y ∈ C.H0 := by
      change C.d (r.map y) = 0
      rw [← r.zd, hy, h.zero_z]
    exact ⟨⟨r.map y,inv⟩,h.connecting_of_lift _ rfl hy.symm⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨y,hy,f,hf⟩ := h.lift c
    rw [h.connecting_of_lift c hy hf,i.on_class,hf,B.cl_d]

theorem exact_h1 : Function.Exact i.h1 r.h1 := by
  intro x
  constructor
  · intro hx
    obtain ⟨f,rfl⟩ := B.d.range.mkQ_surjective x
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero C.d.range).mp hx
    obtain ⟨y,hy⟩ := h.onto z
    have zero : r.z (f-B.d y) = 0 := by
      rw [map_sub,r.zd,hy,hz,sub_self]
    obtain ⟨a,ha⟩ := (h.exact_z _).mp zero
    refine ⟨A.cl a, ?_⟩
    rw [i.on_class,ha,map_sub,B.cl_d,sub_zero]
  · rintro ⟨c,rfl⟩
    obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective c
    change C.cl (r.z (i.z f)) = 0
    rw [h.zero_z,map_zero]

/-- The connecting square with the same rightmost coefficient module
and maps on the two modules to its left. -/
theorem natural {A' B' : Action R G} {i' : A'.Hom B'} {r' : B'.Hom C}
    (h' : Exact i' r') (a : A'.Hom A) (b : B'.Hom B)
    (left : ∀ x, b.map (i'.map x) = i.map (a.map x))
    (right : ∀ y, r.map (b.map y) = r'.map y) (c : C.H0) :
    a.h1 (h'.connecting c) = h.connecting c := by
  obtain ⟨y,hy,f,hf⟩ := h'.lift c
  rw [h'.connecting_of_lift c hy hf,a.on_class]
  symm
  apply h.connecting_of_lift c ((right y).trans hy)
  have sq : i.z (a.z f) = b.z (i'.z f) :=
    Subtype.ext (funext fun g => (left (f.val g)).symm)
  rw [sq,hf,b.zd]

end Exact
#print axioms Exact.connecting
#print axioms Exact.exact_red_connecting
#print axioms Exact.exact_connecting_inc
#print axioms Exact.exact_h1
#print axioms Exact.natural
end NewProof.Selmer.Action
