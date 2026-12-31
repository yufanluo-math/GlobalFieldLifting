module

public import Unconditional.ShapiroInduce

@[expose] public section

noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {R : Type} [CommRing R]

namespace Cosets
variable (W : Cosets G H) [IsTopologicalGroup G]  (A : Action R H)
local notation "I" => W.ind A

def take0 : (I).H0 →ₗ[R] A.H0 :=
  (LinearMap.proj W.o).restrict (by
    intro x hx
    rw [A.invariant_iff]
    intro h
    have e := congrFun (((I).invariant_iff _).mp hx (W.i h)) W.o
    change A.act (W.u W.o (W.i h)) (x (W.shift (W.i h) W.o)) = x W.o at e
    rw [W.u_i,W.sh_i] at e
    exact e)

theorem fixed (t : (I).H0) (x : W.X) : t.val x = t.val W.o := by
  have e := congrFun (((I).invariant_iff _).mp t.property (W.r x)) W.o
  rw [W.app,W.u_r,W.sh_r,map_one] at e
  exact e

theorem iso0 : Function.Bijective (W.take0 A) := by
  constructor
  · intro x y h
    refine Subtype.ext (funext (fun q => ?_))
    rw [W.fixed A x q,W.fixed A y q]
    exact congrArg Subtype.val h
  · intro x
    have h : (fun _ : W.X => x.val) ∈ (I).H0 := by
      apply ((I).invariant_iff (fun _ : W.X => x.val)).mpr
      intro g
      exact funext fun y => (A.invariant_iff _).mp x.property (W.u y g)
    exact ⟨⟨_,h⟩,rfl⟩

def take1 : (I).H1 →ₗ[R] A.H1 :=
  (W.ev A).h1.comp ((I).res W.i W.ci)

def extend1 (y : A.cycles) : (I).cycles := by
  haveI := W.fin
  refine ⟨fun g x => y.val (W.u x g),finite_pi (fun x => y.property.1.comp_continuous (W.cu x)),?_⟩
  intro g h
  funext x
  change y.val (W.u x (g*h)) = y.val (W.u x g) + A.act _ (y.val _)
  rw [W.u_mul,y.property.2]

theorem onto1 : Function.Surjective (W.take1 A) := by
  intro y
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective y
  refine ⟨(I).cl (W.extend1 A f),?_⟩
  change A.cl ((W.ev A).z ((I).resZ W.i W.ci (W.extend1 A f))) = A.cl f
  exact congrArg A.cl (Subtype.ext (funext (fun h => congrArg f.val (W.u_i h))))

theorem injective1 : Function.Injective (W.take1 A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := (I).d.range.mkQ_surjective x
  obtain ⟨a,ha⟩ := (A.zero_iff ((W.ev A).z ((I).resZ W.i W.ci f))).mp hx
  apply ((I).zero_iff f).mpr
  refine ⟨fun q => f.val (W.r q) W.o + a,fun g => ?_⟩
  funext q
  let u := W.u q g
  have e := congrArg (fun k => f.val k W.o) (W.rule q g)
  change f.val (W.i u * W.r (W.shift g q)) W.o = f.val (W.r q * g) W.o at e
  rw [f.property.2,f.property.2,Pi.add_apply,Pi.add_apply,W.app,W.app,W.sh_i,W.u_i,W.u_r,W.sh_r,map_one] at e
  have hh : A.act u a - a = f.val (W.i u) W.o := ha u
  change f.val (W.i u) W.o + A.act u (f.val (W.r (W.shift g q)) W.o) =
    f.val (W.r q) W.o + f.val g q at e
  change A.act u (f.val (W.r (W.shift g q)) W.o + a) - (f.val (W.r q) W.o + a) = f.val g q
  rw [map_add]
  rw [← hh] at e
  rw [eq_sub_of_add_eq' e]
  abel

theorem iso1 : Function.Bijective (W.take1 A) := ⟨W.injective1 A,W.onto1 A⟩

#print axioms iso1
end Cosets
end GlobalProof.FF.Shapiro
end
