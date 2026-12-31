module

public import Unconditional.EulerAction

@[expose] public section


/-!
# Continuous crossed homomorphisms and degree one

The equivalence on cohomology sends each cocycle to its pullback
along the fixed group isomorphism.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open NewProof.Selmer GroundTheory.ProfCoh LiftingAudit
attribute [local instance 2000] Rep.hV2
attribute [local instance 2500] Submodule.module
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (T : NewProof.Selmer.Action ℤ G) (e : H ≃* G)
  (he : Continuous e) (hs : Continuous e.symm)
local notation "A" => rep T e he

def oneCycle (f : T.cycles) : cocycles A 1 :=
  degreeOneCocycleOfCrossedHom A (fun g => f.val (e g)) (f.property.1.comp_continuous he)
    (fun g h => by rw [map_mul]; exact f.property.2 _ _)

theorem oneCycle_apply (f : T.cycles) (g : H) :
    cochainOf A (cocycleι A 1 (oneCycle T e he f)) ![g] = f.val (e g) :=
  degreeOneCocycleOfCrossedHom_value A _ _ _ _

def oneClass : T.cycles →+ cohomology A 1 :=
  AddMonoidHom.mk' (fun f => cohomologyπ A 1 (oneCycle T e he f)) (by
    intro x y
    rw [← map_add]
    apply congrArg (fun z => cohomologyπ A 1 z)
    apply cocycles_ext
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv,map_add,cochainOf_add,Pi.add_apply,oneCycle_apply,oneCycle_apply,oneCycle_apply]
    rfl)

include hs in
theorem oneSurj : Function.Surjective (oneClass T e he) := by
  intro x
  obtain ⟨z,rfl⟩ := cohomologyπ_surjective A 1 x
  let f : G → T.M := fun g => degreeOneCocycleValue A z (e.symm g)
  have hf : IsLocallyConstant f :=
    (isLocallyConstant_cochainOf (cocycleι A 1 z)).comp_continuous
      (continuous_pi fun i : Fin 1 => by fin_cases i; exact hs)
  have hm (g h : G) : f (g*h) = f g + T.act g (f h) := by
    obtain ⟨g,rfl⟩ := e.surjective g
    obtain ⟨h,rfl⟩ := e.surjective h
    unfold f degreeOneCocycleValue
    rw [← map_mul,e.symm_apply_apply,e.symm_apply_apply,e.symm_apply_apply]
    have q := OrderTwo.cocycle_one A z g h
    rw [rep_apply] at q
    apply Eq.symm
    exact sub_eq_zero.mp (by convert q using 1; abel)
  let u : T.cycles := ⟨f,hf,hm⟩
  have hu : oneCycle T e he u = z := by
    apply cocycles_ext
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv,oneCycle_apply]
    change cochainOf A (cocycleι A 1 z) ![e.symm (e (v 0))] = _
    rw [e.symm_apply_apply]
  exact ⟨u,congrArg (fun t => cohomologyπ A 1 t) hu⟩

theorem oneKer (f : T.cycles) : oneClass T e he f = 0 ↔ f ∈ T.d.range := by
  change cohomologyπ A 1 (oneCycle T e he f) = 0 ↔ _
  rw [degreeOneCocycle_zero_iff_boundary]
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,Subtype.ext (funext ?_)⟩
    intro g
    obtain ⟨g,rfl⟩ := e.surjective g
    exact (h g).symm.trans (oneCycle_apply T e he f g)
  · rintro ⟨m,rfl⟩
    exact ⟨m,fun g => oneCycle_apply T e he (T.d m) g⟩

def one : T.H1 ≃+ cohomology A 1 :=
  quotientEquiv T.d.range (oneClass T e he) (oneSurj T e he hs) (oneKer T e he)

theorem one_apply (f : T.cycles) :
    one T e he hs (T.cl f) = cohomologyπ A 1 (oneCycle T e he f) := rfl

#print axioms one
#print axioms one_apply
end GlobalProof.FF.Euler
end
