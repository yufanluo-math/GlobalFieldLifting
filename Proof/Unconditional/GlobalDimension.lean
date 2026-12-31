module

public import Unconditional.GlobalEuler
public import Unconditional.GlobalShift

@[expose] public section


/-!
# Dimension shifting on continuous cochains

The consequence used here of the Euler calculation is surjectivity
on normalized or unnormalized degree-two cocycles in a finite quotient
of modules. The finite coinduced module can depend on the three-cocycle.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R]

def diff (A : Action R G) (f : G → G → A.M) (g h k : G) : A.M :=
  A.act g (f h k) - f (g*h) k + f g (h*k) - f g h

omit [IsTopologicalGroup G] in
theorem hom_diff {A B : Action R G} (i : A.Hom B) (f : G → G → A.M) (g h k : G) :
    i.map (diff A f g h k) = diff B (fun a b => i.map (f a b)) g h k := by
  rw [diff,diff,map_sub,map_add,map_sub,i.equiv]

omit [IsTopologicalGroup G] in
theorem diff_sub (A : Action R G) (f f' : G → G → A.M) (g h k : G) :
    diff A (f-f') g h k = diff A f g h k - diff A f' g h k := by
  simp only [diff,Pi.sub_apply,map_sub]
  abel

omit [IsTopologicalGroup G] in
theorem diff_zero_iff (A : Action R G) (f : G → G → A.M) :
    (∀ g h k, diff A f g h k = 0) ↔
    (∀ g h k, f g h + f (g*h) k = A.act g (f h k) + f g (h*k)) := by
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun k => ?_
  rw [diff,sub_add_eq_add_sub,sub_eq_zero,sub_eq_iff_eq_add,eq_comm]

theorem descend {A B C : Action R G} {i : A.Hom B} {r : B.Hom C} (ex : Action.Exact i r)
    (ea : Euler A) (eb : Euler B) (ec : Euler C)
    (z : G → G → G → A.M) (F : G → G → B.M) (hc : IsLocallyConstant (Function.uncurry F))
    (hz : ∀ g h k, diff B F g h k = i.map (z g h k)) :
    ∃ f : G → G → A.M, IsLocallyConstant (Function.uncurry f) ∧
      ∀ g h k, diff A f g h k = z g h k := by
  let f : C.Z2 := ⟨fun g h => r.map (F g h),hc.comp r.map,(diff_zero_iff _ _).mp (by
    intro g h k
    rw [← hom_diff,hz,ex.zero])⟩
  obtain ⟨b,hb⟩ := z2_surj ex ea eb ec f
  have he (g h : G) : ∃ a, i.map a = (F-b.val) g h := by
    apply (ex.exact _).mp
    have eq : r.map (b.val g h) = r.map (F g h) :=
      congrFun (congrFun (congrArg Subtype.val hb) g) h
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,eq,sub_self]
  choose y hy using he
  have lc : IsLocallyConstant (Function.uncurry y) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    rintro ⟨g,k⟩
    filter_upwards [(hc.sub b.property.1).eventually_eq (g,k)] with ⟨u,v⟩ h
    exact ex.inj ((hy u v).trans (h.trans (hy g k).symm))
  refine ⟨y,lc,?_⟩
  intro g h k
  have eq : (fun a b => i.map (y a b)) = F - b.val := funext fun a => funext (hy a)
  apply ex.inj
  rw [hom_diff,eq,diff_sub,hz,(diff_zero_iff B b.val).mpr b.property.2,sub_zero]

/-- The common Euler identity for all finite coefficients killed by n. -/
def AllEuler (G R : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing R] (n : ℕ) : Prop :=
  ∀ T : Action R G, Finite T.M → (∀ x : T.M, n • x = 0) → Euler T

variable [CompactSpace G]

theorem primitive {n : ℕ} (e : AllEuler G R n)
    (A : Action R G) [Finite A.M] (hk : ∀ x : A.M, n • x = 0)
    (z : G → G → G → A.M) (hc : IsLocallyConstant (fun x : G × G × G => z x.1 x.2.1 x.2.2))
    (hcoc : ∀ a b g h, A.act a (z b g h) - z (a*b) g h + z a (b*g) h -
      z a b (g*h) + z a b g = 0) :
    ∃ f : G → G → A.M, IsLocallyConstant (Function.uncurry f) ∧
      ∀ g h k, diff A f g h k = z g h k := by
  obtain ⟨W,hw,hwz⟩ := window A (fun g (x : G × G) => z g x.1 x.2) hc
  let i := W.embed hw
  let B := W.induced A
  haveI := W.fin
  haveI := W.inducedFinite A
  have kill := W.kill_induced A n hk
  let F : G → G → B.M := fun g h x => z (W.pick x) g h
  have lc : IsLocallyConstant (Function.uncurry F) := by
    refine finite_pi (f := fun (t : G × G) x => z (W.pick x) t.1 t.2) fun x => ?_
    exact hc.comp_continuous (show Continuous (fun t : G × G => (W.pick x,t))
      from continuous_const.prodMk continuous_id)
  refine descend (quotientExact i (W.embed_inj hw)) (e A inferInstance hk)
    (e B inferInstance kill) (e (cok i) (quotientFinite i) (kill_cok i n kill)) z F lc ?_
  intro g h k
  funext x
  change z (W.pick (W.point (W.pick x * g))) h k - z (W.pick x) (g*h) k +
    z (W.pick x) g (h*k) - z (W.pick x) g h = A.act (W.pick x) (z g h k)
  have eq : z (W.pick (W.point (W.pick x * g))) h k = z (W.pick x * g) h k :=
    hwz _ (h,k)
  rw [eq]
  have he := hcoc (W.pick x) g h k
  rw [← sub_eq_zero,← neg_eq_zero,← he]
  abel
#print axioms primitive
end GlobalProof.FF.GlobalLong
end
