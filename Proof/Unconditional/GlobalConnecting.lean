module

public import Unconditional.GlobalLong

@[expose] public section


/-! The connecting map from crossed homomorphisms into second cohomology. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Action R G} {i : A.Hom B} {r : B.Hom C} (h : Action.Exact i r)

abbrev class2 (A : Action R G) : A.Z2 →ₗ[R] A.H2 := A.d1.range.mkQ

theorem kill2 (a : A.C1) : class2 A (A.d1 a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩

theorem on_class2 (i : A.Hom B) (f : A.Z2) :
    h2 i (class2 A f) = class2 B (z2 i f) := rfl

include h

theorem lift (f : C.cycles) :
    ∃ y : B.C1, c1 r y = includeZ f ∧ ∃ g : A.Z2, z2 i g = B.d1 y := by
  obtain ⟨y,hy⟩ := c1_surj h (includeZ f)
  refine ⟨y,hy,(z2_exact h _).mp ?_⟩
  rw [zd,hy,incl_lc]

theorem independent {x y : B.C1} {f g : A.Z2}
    (e : c1 r x = c1 r y) (ef : z2 i f = B.d1 x) (eg : z2 i g = B.d1 y) :
    class2 A f = class2 A g := by
  obtain ⟨u,hu⟩ := (c1_exact h _).mp (show c1 r (x-y) = 0 by rw [map_sub,e,sub_self])
  have eq : f-g = A.d1 u := by
    apply z2_inj h
    rw [map_sub,ef,eg,zd,hu,map_sub]
  rw [← sub_eq_zero,← map_sub,eq,kill2]

def picked (f : C.cycles) : A.H2 := class2 A (lift h f).choose_spec.2.choose

theorem read (f : C.cycles) {y : B.C1} {g : A.Z2}
    (hy : c1 r y = includeZ f) (hg : z2 i g = B.d1 y) : picked h f = class2 A g :=
  independent h ((lift h f).choose_spec.1.trans hy.symm)
    (lift h f).choose_spec.2.choose_spec hg

def connecting : C.cycles →ₗ[R] A.H2 where
  toFun := picked h
  map_add' f g := by
    obtain ⟨x,hx,u,hu⟩ := lift h f
    obtain ⟨y,hy,v,hv⟩ := lift h g
    rw [read h f hx hu,read h g hy hv,← map_add]
    exact read h _ (y := x+y) (by rw [map_add,hx,hy]; rfl)
      (by rw [map_add,hu,hv,map_add])
  map_smul' a f := by
    obtain ⟨x,hx,u,hu⟩ := lift h f
    change picked h (a • f) = a • picked h f
    rw [read h f hx hu,← map_smul]
    exact read h _ (y := a • x) (by rw [map_smul,hx]; rfl)
      (by rw [map_smul,hu,map_smul])

theorem connecting_apply (f : C.cycles) {y : B.C1} {g : A.Z2}
    (hy : c1 r y = includeZ f) (hg : z2 i g = B.d1 y) :
    connecting h f = class2 A g := read h f hy hg

theorem exact_z_connecting : Function.Exact r.z (connecting h) := by
  intro f
  constructor
  · intro hf
    obtain ⟨y,hy,g,hg⟩ := lift h f
    rw [connecting_apply h f hy hg] at hf
    obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero A.d1.range).mp hf
    have e : B.d1 (y - c1 i a) = 0 := by
      rw [map_sub,← zd,ha,hg,sub_self]
    obtain ⟨b,hb⟩ := (incl_iff _).mp e
    refine ⟨b,?_⟩
    have he : c1 r (includeZ b) = includeZ f := by
      rw [hb,map_sub,hy,(c1_exact h _).mpr ⟨a,rfl⟩,sub_zero]
    exact Subtype.ext (congrArg (fun x : C.C1 => x.val) he)
  · rintro ⟨b,rfl⟩
    rw [connecting_apply h _ (y := includeZ b) (g := 0) rfl
      (by rw [map_zero,incl_lc]),map_zero]

theorem exact_connecting_h2 : Function.Exact (connecting h) (h2 i) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g,rfl⟩ := A.d1.range.mkQ_surjective x
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero B.d1.range).mp hx
    change B.d1 y = z2 i g at hy
    have e : C.d1 (c1 r y) = 0 := by
      rw [← zd,hy,(z2_exact h _).mpr ⟨g,rfl⟩]
    obtain ⟨f,hf⟩ := (incl_iff _).mp e
    exact ⟨f,connecting_apply h _ hf.symm hy.symm⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨y,hy,g,hg⟩ := lift h f
    rw [connecting_apply h f hy hg,on_class2,hg,kill2]

theorem exact_h2 : Function.Exact (h2 i) (h2 r) := by
  intro x
  constructor
  · intro hx
    obtain ⟨g,rfl⟩ := B.d1.range.mkQ_surjective x
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero C.d1.range).mp hx
    change C.d1 z = z2 r g at hz
    obtain ⟨y,hy⟩ := c1_surj h z
    have e : z2 r (g-B.d1 y) = 0 := by
      rw [map_sub,zd,hy,hz,sub_self]
    obtain ⟨a,ha⟩ := (z2_exact h _).mp e
    refine ⟨class2 A a,?_⟩
    rw [on_class2,ha,map_sub,kill2,sub_zero]
  · rintro ⟨a,rfl⟩
    obtain ⟨f,rfl⟩ := A.d1.range.mkQ_surjective a
    change class2 C (z2 r (z2 i f)) = 0
    rw [(z2_exact h _).mpr ⟨f,rfl⟩,map_zero]
end GlobalProof.FF.GlobalLong
end
