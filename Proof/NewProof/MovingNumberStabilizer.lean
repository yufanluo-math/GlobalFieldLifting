module

public import NewProof.InertiaUnramified
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A finite quotient preserving the inertial kernel of a 2-cochain

Take the simultaneous two-sided stabilizer on translates of both
arguments. Its openness follows from compactness and local constancy.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 290000
variable {G : Type} [Group G] {m : ℕ} {ε : G →* (ZMod m)ˣ} {c : G → G → ZMod m}


def stabilizer (ε : G →* (ZMod m)ˣ) (c : G → G → ZMod m) : Subgroup G where
  carrier := {g | ε g = 1 ∧ ∀ x y z,
    c (x * g * y) z = c (x*y) z ∧ c z (x * g * y) = c z (x*y)}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨eg,cg⟩ ⟨eh,ch⟩
    refine ⟨by rw [map_mul,eg,eh,one_mul],fun x y z => ?_⟩
    rw [← mul_assoc,(ch (x*g) y z).1,(ch (x*g) y z).2]
    exact cg x y z
  inv_mem' := by
    rintro g ⟨eg,cg⟩
    refine ⟨by rw [map_inv,eg,inv_one],fun x y z => ?_⟩
    simpa only [inv_mul_cancel_right] using
      And.intro (cg (x * g⁻¹) y z).1.symm (cg (x * g⁻¹) y z).2.symm

instance stabilizer_normal : (stabilizer ε c).Normal where
  conj_mem := by
    rintro n ⟨en,cn⟩ g
    refine ⟨by rw [map_mul,map_mul,map_inv,en,mul_one,mul_inv_cancel],fun x y z => ?_⟩
    simpa only [mul_assoc,mul_inv_cancel_left] using cn (x*g) (g⁻¹*y) z

theorem mem_stabilizer (I : G → Prop) (normal : ∀ g, I g → ∀ y, I (y⁻¹*g*y))
    (e : ∀ g, I g → ε g = 1)
    (u : ∀ g, I g → ∀ x y, c (x*g) y = c x y ∧ c x (y*g) = c x y)
    (g : G) (hg : I g) : g ∈ stabilizer ε c := by
  refine ⟨e g hg,fun x y z => ?_⟩
  rw [show x*g*y = x*y*(y⁻¹*g*y) by group]
  exact ⟨(u _ (normal g hg y) (x*y) z).1,(u _ (normal g hg y) z (x*y)).2⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem constant_curry {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [CompactSpace V]
    (f : U → V → W) (h : IsLocallyConstant (Function.uncurry f)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ho : IsOpen {t : U × V | f t.1 t.2 = f x t.2} := by
    have h' : IsLocallyConstant (fun t : U × V => f x t.2) :=
      h.comp_continuous (continuous_const.prodMk continuous_snd)
    exact (h.prodMk h') {a | a.1 = a.2}
  obtain ⟨s,t,hs,_,hx,ht,a⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_univ (X := V)) ho (by
      rintro ⟨u,v⟩ ⟨hu,_⟩
      exact congrArg (fun z => f z v) (show u = x from hu))
  filter_upwards [hs.mem_nhds (hx (Set.mem_singleton x))] with y hy
  exact funext fun z => a (show (y,z) ∈ s ×ˢ t from ⟨hy,ht (Set.mem_univ z)⟩)

theorem stabilizer_lc (he : IsLocallyConstant ε) (hc : IsLocallyConstant (Function.uncurry c)) :
    IsLocallyConstant (QuotientGroup.mk' (stabilizer ε c)) := by
  let v : G → G × G × G → ZMod m × ZMod m := fun g t =>
    (c (t.1 * g * t.2.1) t.2.2,c t.2.2 (t.1 * g * t.2.1))
  have hv : IsLocallyConstant v := by
    apply constant_curry
    exact (hc.comp_continuous (show Continuous
      (fun t : G × G × G × G => (t.2.1*t.1*t.2.2.1,t.2.2.2)) by fun_prop)).prodMk
      (hc.comp_continuous (show Continuous
        (fun t : G × G × G × G => (t.2.2.2,t.2.1*t.1*t.2.2.1)) by fun_prop))
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [((he.prodMk hv).comp_continuous
    (show Continuous (fun h : G => g⁻¹*h) by fun_prop)).eventually_eq g] with h hh
  symm
  apply QuotientGroup.eq.mpr
  change (ε (g⁻¹*h),v (g⁻¹*h)) = (ε (g⁻¹*g),v (g⁻¹*g)) at hh
  rw [inv_mul_cancel,map_one] at hh
  refine ⟨congrArg Prod.fst hh,fun x y z => ?_⟩
  have a : v (g⁻¹*h) (x,y,z) = v 1 (x,y,z) := congrFun (congrArg Prod.snd hh) _
  simpa only [v,mul_one,Prod.mk.injEq] using a

#print axioms stabilizer_lc
end NewProof.Moving.Number
