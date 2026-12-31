module

public import NewProof.SelmerEulerCycles

@[expose] public section


/-!
# Exactness through degree two for finite discrete coefficients

The connecting arrow starts on one-cocycles. Keeping the coboundaries
makes the cardinality computation a six-term calculation.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Action R G} (i : A.Hom B) (r : B.Hom C)

def c1 : A.C1 →ₗ[R] B.C1 where
  toFun f := ⟨i.map ∘ f.val, (show IsLocallyConstant f.val from f.property).comp i.map⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add i.map _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul i.map _ _)

def z2 : A.Z2 →ₗ[R] B.Z2 where
  toFun f := ⟨fun x y => i.map (f.val x y), f.property.1.comp i.map, by
    intro g h k
    dsimp
    rw [← i.equiv,← map_add,← map_add,f.property.2]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_add i.map _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => funext fun _ => map_smul i.map _ _)

theorem zd (f : A.C1) : z2 i (A.d1 f) = B.d1 (c1 i f) := by
  apply Subtype.ext
  funext g h
  change i.map (A.act g (f.val h) - f.val (g*h) + f.val g) =
    B.act g (i.map (f.val h)) - i.map (f.val (g*h)) + i.map (f.val g)
  rw [map_add,map_sub,i.equiv]

def h2 : A.H2 →ₗ[R] B.H2 := A.d1.range.mapQ B.d1.range (z2 i) (by
  rintro _ ⟨f,rfl⟩
  exact ⟨_,(zd i f).symm⟩)

def includeZ (f : A.cycles) : A.C1 := ⟨f.val,f.property.1⟩

theorem incl_lc (f : A.cycles) : A.d1 (includeZ f) = 0 := by
  apply Subtype.ext
  funext g h
  change A.act g (f.val h) - f.val (g*h) + f.val g = 0
  rw [f.property.2]
  abel

theorem incl_iff (f : A.C1) : A.d1 f = 0 ↔ ∃ x : A.cycles, includeZ x = f := by
  constructor
  · exact fun hf => ⟨A.ker_d1 ⟨f,hf⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact incl_lc x

variable {i r} (h : Action.Exact i r)

include h
omit [IsTopologicalGroup G]

theorem c1_surj : Function.Surjective (c1 r) := by
  choose l hl using h.onto
  intro f
  refine ⟨⟨l ∘ f.val,(show IsLocallyConstant f.val from f.property).comp l⟩,?_⟩
  exact Subtype.ext (funext fun g => hl _)

theorem c1_exact : Function.Exact (c1 i) (c1 r) := by
  intro f
  constructor
  · intro hf
    have he (x : G) : ∃ a, i.map a = f.val x :=
      (h.exact _).mp (congrFun (congrArg Subtype.val hf) x)
    choose a ha using he
    have lc : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro g
      filter_upwards [(show IsLocallyConstant f.val from f.property).eventually_eq g] with x hx
      exact h.inj ((ha x).trans (hx.trans (ha g).symm))
    exact ⟨⟨a,lc⟩,Subtype.ext (funext ha)⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun g => h.zero (x.val g))

theorem z2_inj : Function.Injective (z2 i) := by
  intro f g e
  apply Subtype.ext
  exact funext fun x => funext fun y =>
    h.inj (congrFun (congrFun (congrArg Subtype.val e) x) y)

theorem z2_exact : Function.Exact (z2 i) (z2 r) := by
  intro f
  constructor
  · intro hf
    have he (x y : G) : ∃ a, i.map a = f.val x y :=
      (h.exact _).mp (congrFun (congrFun (congrArg Subtype.val hf) x) y)
    choose a ha using he
    have lc : IsLocallyConstant (Function.uncurry a) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      rintro ⟨g,k⟩
      filter_upwards [f.property.1.eventually_eq (g,k)] with ⟨x,y⟩ hx
      exact h.inj ((ha x y).trans (hx.trans (ha g k).symm))
    have cyc (g t k : G) : a g t + a (g*t) k = A.act g (a t k) + a g (t*k) := by
      apply h.inj
      rw [map_add,map_add,i.equiv,ha,ha,ha,ha,f.property.2]
    exact ⟨⟨a,lc,cyc⟩,Subtype.ext (funext fun x => funext (ha x))⟩
  · rintro ⟨x,rfl⟩
    exact Subtype.ext (funext fun g => funext fun k => h.zero (x.val g k))
end GlobalProof.FF.GlobalLong
end
