module

public import Unconditional.EulerAction

@[expose] public section


/-!
# Continuous two-cocycles

Pullback sends cochains to cochains, preserves the differential, and
takes each additive class to the class of the corresponding cocycle.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open NewProof.Selmer GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2
attribute [local instance 2500] Submodule.module
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (T : NewProof.Selmer.Action ℤ G) (e : H ≃* G)
  (he : Continuous e) (hs : Continuous e.symm)
local notation "A" => rep T e he

def twoCo (f : T.Z2) : (cochainsComplex A).X 2 :=
  mkCochain A (fun v : Fin 2 → H => f.val (e (v 0)) (e (v 1)))
    (f.property.1.comp_continuous
      ((he.comp (continuous_apply 0)).prodMk (he.comp (continuous_apply 1))))

def twoCycle (f : T.Z2) : cocycles A 2 :=
  (cochainsComplex A).cyclesMk (twoCo T e he f) 3 (by simp) (by
    change ((cochainsComplex A).d 2 3).hom (twoCo T e he f) = 0
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
    rw [hv,OrderTwo.cochainOf_d_two,cochainOf_zero,Pi.zero_apply]
    change T.act (e (v 0)) (f.val (e (v 1)) (e (v 2))) -
      f.val (e (v 0 * v 1)) (e (v 2)) + f.val (e (v 0)) (e (v 1 * v 2)) -
      f.val (e (v 0)) (e (v 1)) = 0
    rw [map_mul,map_mul]
    have hh := f.property.2 (e (v 0)) (e (v 1)) (e (v 2))
    rw [sub_eq_zero, sub_add_eq_add_sub, ← hh, add_sub_cancel_right])

theorem twoCycle_apply (f : T.Z2) (g h : H) :
    cochainOf A (cocycleι A 2 (twoCycle T e he f)) ![g,h] = f.val (e g) (e h) := by
  have h : cocycleι A 2 (twoCycle T e he f) = twoCo T e he f :=
    (cochainsComplex A).i_cyclesMk _ _ _ _
  rw [h]
  rfl

def twoClass : T.Z2 →+ cohomology A 2 :=
  AddMonoidHom.mk' (fun f => cohomologyπ A 2 (twoCycle T e he f)) (by
    intro x y
    rw [← map_add]
    apply congrArg (fun z => cohomologyπ A 2 z)
    apply cocycles_ext
    funext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,map_add,cochainOf_add,Pi.add_apply,twoCycle_apply,twoCycle_apply,twoCycle_apply]
    rfl)

include hs in
theorem twoSurj : Function.Surjective (twoClass T e he) := by
  intro x
  obtain ⟨z,rfl⟩ := cohomologyπ_surjective A 2 x
  let f : G → G → T.M := fun g h => cochainOf A (cocycleι A 2 z) ![e.symm g,e.symm h]
  have hf : IsLocallyConstant (Function.uncurry f) :=
    (isLocallyConstant_cochainOf (cocycleι A 2 z)).comp_continuous
      (continuous_pi fun i : Fin 2 => by
        fin_cases i
        · exact hs.comp continuous_fst
        · exact hs.comp continuous_snd)
  have hm (g h k : G) : f g h + f (g*h) k = T.act g (f h k) + f g (h*k) := by
    obtain ⟨g,rfl⟩ := e.surjective g
    obtain ⟨h,rfl⟩ := e.surjective h
    obtain ⟨k,rfl⟩ := e.surjective k
    unfold f
    simp only [← map_mul, e.symm_apply_apply]
    have q := OrderTwo.cocycle_two A z g h k
    rw [rep_apply] at q
    exact (sub_eq_zero.mp (by convert q using 1; abel)).symm
  let u : T.Z2 := ⟨f,hf,hm⟩
  have hu : twoCycle T e he u = z := by
    apply cocycles_ext
    funext v
    have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    rw [hv,twoCycle_apply]
    change cochainOf A (cocycleι A 2 z) ![e.symm (e (v 0)),e.symm (e (v 1))] = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  exact ⟨u,congrArg (fun t => cohomologyπ A 2 t) hu⟩

variable [IsTopologicalGroup G]
include hs in
theorem twoKer (f : T.Z2) : twoClass T e he f = 0 ↔ f ∈ T.d1.range := by
  change cohomologyπ A 2 (twoCycle T e he f) = 0 ↔ _
  rw [cohomologyπ_two_eq_zero_iff]
  constructor
  · rintro ⟨w,hw,hm⟩
    refine ⟨⟨fun x => w (e.symm x),hw.comp_continuous hs⟩,Subtype.ext (funext ?_)⟩
    intro g
    funext h
    obtain ⟨g,rfl⟩ := e.surjective g
    obtain ⟨h,rfl⟩ := e.surjective h
    change T.act (e g) (w (e.symm (e h))) - w (e.symm (e g * e h)) + w (e.symm (e g)) =
      f.val (e g) (e h)
    rw [← map_mul,e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply]
    exact (hm g h).symm.trans (twoCycle_apply T e he f g h)
  · rintro ⟨w,rfl⟩
    refine ⟨fun g => w.val (e g),(show IsLocallyConstant w.val from w.property).comp_continuous he,?_⟩
    intro g h
    rw [twoCycle_apply]
    simp only [map_mul]
    rfl

def two : T.H2 ≃+ cohomology A 2 :=
  quotientEquiv T.d1.range (twoClass T e he) (twoSurj T e he hs) (twoKer T e he hs)

theorem two_apply (f : T.Z2) :
    two T e he hs (T.d1.range.mkQ f) = cohomologyπ A 2 (twoCycle T e he f) := rfl

#print axioms two
#print axioms two_apply
end GlobalProof.FF.Euler
end
