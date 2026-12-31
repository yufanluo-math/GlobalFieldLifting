module

public import Unconditional.ShapiroOne

@[expose] public section

noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {R : Type} [CommRing R]

namespace Cosets
variable (W : Cosets G H) [IsTopologicalGroup G] [IsTopologicalGroup H] (A : Action R H)
local notation "I" => W.ind A

set_option backward.isDefEq.respectTransparency false

def take2 : (I).H2 →ₗ[R] A.H2 :=
  (h2 (W.ev A)).comp ((I).res2 W.i W.ci)

def pull (z : (I).Z2) : A.Z2 := by
  refine ⟨fun h k => z.val (W.i h) (W.i k) W.o,?_,?_⟩
  · exact (z.property.1.comp_continuous (W.ci.prodMap W.ci)).comp
      (fun t : (I).M => t W.o)
  intro g h k
  have he := congrFun (z.property.2 (W.i g) (W.i h) (W.i k)) W.o
  rw [Pi.add_apply,Pi.add_apply,W.app,W.sh_i,W.u_i] at he
  dsimp only
  rw [map_mul,map_mul]
  exact he

theorem on_two (z : (I).Z2) : W.take2 A (class2 (I) z) = class2 A (W.pull A z) := rfl

def primitive (z : (I).Z2) (a : A.C1) : (I).C1 := by
  haveI := W.fin
  refine ⟨fun g x => z.val (W.r x) g W.o + a.val (W.u x g)
      - z.val (W.i (W.u x g)) (W.r (W.shift g x)) W.o,?_⟩
  apply finite_pi
  intro x
  have ha : IsLocallyConstant a.val := a.property
  have h₁ : IsLocallyConstant (fun g => z.val (W.r x) g) :=
    z.property.1.comp_continuous (f:=fun g => (W.r x,g)) (continuous_const.prodMk continuous_id)
  have h₂ : IsLocallyConstant (fun g => z.val (W.i (W.u x g)) (W.r (W.shift g x))) :=
    z.property.1.comp_continuous (f:=fun g => (W.i (W.u x g),W.r (W.shift g x)))
      ((W.ci.comp (W.cu x)).prodMk (((W.lc_shift x).comp W.r).continuous))
  exact ((h₁.comp (fun t : (I).M => t W.o)).add (ha.comp_continuous (W.cu x))).sub
    (h₂.comp (fun t : (I).M => t W.o))

theorem differential (z : (I).Z2) (a : A.C1) (ha : A.d1 a = W.pull A z) :
    (I).d1 (W.primitive A z a) = z := by
  apply Subtype.ext
  funext g h x
  let y := W.shift g x
  let t := W.shift h y
  let u := W.u x g
  let v := W.u y h
  let Z (r s : G) := z.val r s W.o
  have h1 (q : W.X) (r s : G) :
      Z (W.r q) r + Z (W.r q*r) s = z.val r s q + Z (W.r q) (r*s) := by
    have hz := congrFun (z.property.2 (W.r q) r s) W.o
    rw [Pi.add_apply,Pi.add_apply,W.app,W.u_r,W.sh_r,map_one] at hz
    exact hz
  have h2' (k : H) (r s : G) :
      Z (W.i k) r + Z (W.i k*r) s = A.act k (Z r s) + Z (W.i k) (r*s) := by
    have hz := congrFun (z.property.2 (W.i k) r s) W.o
    rw [Pi.add_apply,Pi.add_apply,W.app,W.u_i,W.sh_i] at hz
    exact hz
  have hu : W.i u * W.r y = W.r x * g := W.rule x g
  have hv : W.i v * W.r t = W.r y * h := W.rule y h
  have hu' : Z (W.i u) (W.i v) = A.act u (a.val v) - a.val (u*v) + a.val u :=
    (congrFun (congrFun (congrArg Subtype.val ha) u) v).symm
  have e₁ := h1 x g h
  have e₂ := h2' u (W.r y) h
  have e₃ := h2' u (W.i v) (W.r t)
  rw [hu] at e₂
  rw [hv,hu',← map_mul] at e₃
  change A.act u (Z (W.r y) h + a.val v - Z (W.i v) (W.r t)) -
    (Z (W.r x) (g*h) + a.val (W.u x (g*h)) - Z (W.i (W.u x (g*h))) (W.r (W.shift (g*h) x))) +
    (Z (W.r x) g + a.val u - Z (W.i u) (W.r y)) = z.val g h x
  rw [W.u_mul,← W.sh_mul,map_sub,map_add]
  change A.act u (Z (W.r y) h) + A.act u (a.val v) - A.act u (Z (W.i v) (W.r t)) -
    (Z (W.r x) (g*h) + a.val (u*v) - Z (W.i (u*v)) (W.r t)) +
    (Z (W.r x) g + a.val u - Z (W.i u) (W.r y)) = z.val g h x
  rw [eq_sub_of_add_eq e₃.symm,eq_sub_of_add_eq e₂.symm,eq_sub_of_add_eq e₁.symm]
  abel

theorem injective2 : Function.Injective (W.take2 A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨z,rfl⟩ := (I).d1.range.mkQ_surjective x
  change W.take2 A (class2 (I) z) = 0 at hx
  rw [W.on_two] at hx
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,W.differential A z a ha⟩

#print axioms injective2
end Cosets
end GlobalProof.FF.Shapiro
end
