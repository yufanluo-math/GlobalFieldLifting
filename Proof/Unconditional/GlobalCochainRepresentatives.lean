module

public import Unconditional.GlobalCochainDescent
public import NewProof.SelmerEulerTwo

@[expose] public section


/-!
# Lifts of classes killed by inflation

Fix a representative for each class. The difference of two primitives
that descends to the quotient forces the two classes to agree. The
descended difference is then a one-cocycle, as the representatives are
the same.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer
set_option maxHeartbeats 750000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 90000
set_option Elab.async false

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : V → Type} [∀ v, Group (U v)] [∀ v, TopologicalSpace (U v)]
    {Y : Places G U} {S : Finset V}
    {R : Type} [CommRing R]

def representative (A : Action R (Y.group S)) (x : A.H2) : A.Z2 :=
  (A.d1.range.mkQ_surjective x).choose

theorem representative_class (A : Action R (Y.group S)) (x : A.H2) :
    A.d1.range.mkQ (representative A x) = x := (A.d1.range.mkQ_surjective x).choose_spec

variable (A : Action R (Y.group S)) (tr : ∀ g m, A.act g m = m)

def Realizes (x : A.H2) (f : G → A.M) : Prop :=
  ∀ g h, f h - f (g*h) + f g = (representative A x).val (Y.proj S g) (Y.proj S h)

include tr in
theorem realize (x : A.H2)
    (hx : A.res2 (Y.proj S) (Y.quotient S).continuous x = 0) :
    ∃ f : G → A.M, IsLocallyConstant f ∧ Realizes A x f := by
  rw [← representative_class A x] at hx
  let B := A.restrict (Y.proj S) (Y.quotient S).continuous
  obtain ⟨f,hf⟩ := (Submodule.Quotient.mk_eq_zero B.d1.range).mp hx
  refine ⟨f.val,f.property,fun g h => ?_⟩
  have eq := congrFun (congrFun (congrArg Subtype.val hf) g) h
  rw [← tr (Y.proj S g) (f.val h)]
  exact eq

namespace Realizes
variable {A} {x y : A.H2} {f t : G → A.M}

theorem primitive (hf : Realizes A x f) : Primitive Y S f :=
  ⟨(representative A x).val,hf⟩

theorem add_hom (hf : Realizes A x f) (ht : ∀ g h, t (g*h) = t g + t h) :
    Realizes A x (fun g => f g + t g) := by
  intro g h
  dsimp only
  rw [ht,← hf]
  abel

include tr in
theorem difference (hf : Realizes A x f) (ht : Realizes A y t)
    (desc : ∃ F : Y.group S → A.M, IsLocallyConstant F ∧ ∀ g, F (Y.proj S g) = f g - t g) :
    x = y ∧ ∃ j : A.H1, ∀ g, A.eval (Y.proj S g) (tr _) j = f g - t g := by
  obtain ⟨F,lc,hF⟩ := desc
  have hf' (g h : Y.group S) :
      A.act g (F h) - F (g*h) + F g =
        (representative A x).val g h - (representative A y).val g h := by
    obtain ⟨a,rfl⟩ := (Y.quotient S).surjective g
    obtain ⟨b,rfl⟩ := (Y.quotient S).surjective h
    rw [tr,← map_mul,hF,hF,hF,← hf,← ht]
    abel
  have xy : x = y := by
    rw [← representative_class A x,← representative_class A y,← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero A.d1.range).mpr
    exact ⟨⟨F,lc⟩,Subtype.ext (funext fun g => funext fun h => hf' g h)⟩
  subst y
  have cyc (g h : Y.group S) : F (g*h) = F g + A.act g (F h) := by
    have eq := hf' g h
    rw [sub_self] at eq
    rw [← sub_eq_zero,show F (g*h) - (F g + A.act g (F h)) =
      -(A.act g (F h) - F (g*h) + F g) from by abel,eq,neg_zero]
  exact ⟨rfl,A.cl ⟨F,lc,cyc⟩,hF⟩

end Realizes

#print axioms realize
#print axioms Realizes.difference
end GlobalProof.FF.Kummer
end
