module

public import GlobalProof.NormalizeBrauer
public import GroundTheory.ProfiniteCohomology.RealPlaces.OrderTwo

@[expose] public section


/-! Comparison of multiplicative factor sets with locally constant
inhomogeneous two-cocycles. Only the differential formulas from
OrderTwo enter. The Galois group can be infinite. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsSepClosure F E]
local notation "Au" => galUnitsZ F E
local notation "G" => Gal(E/F)

def asCochain (z : brauerCycles F E) : (cochainsComplex Au).X 2 :=
  mkCochain Au (fun v : Fin 2 → G => Additive.ofMul (z.val (v 0) (v 1)))
    ((z.property.1.comp_continuous (show Continuous (fun v : Fin 2 → G => (v 0,v 1)) from
      (continuous_apply 0).prodMk (continuous_apply 1))).comp
      Additive.ofMul)

theorem asCochain_closed (z : brauerCycles F E) :
    ((cochainsComplex Au).d 2 3).hom (asCochain z) = 0 := by
  apply cochainOf_injective
  funext v
  have hv : v = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  rw [hv,OrderTwo.cochainOf_d_two,cochainOf_zero,Pi.zero_apply]
  change Additive.ofMul (action F E (v 0) (z.val (v 1) (v 2))) -
    Additive.ofMul (z.val (v 0 * v 1) (v 2)) +
    Additive.ofMul (z.val (v 0) (v 1 * v 2)) - Additive.ofMul (z.val (v 0) (v 1)) = 0
  rw [sub_eq_zero,sub_add_eq_add_sub,sub_eq_iff_eq_add]
  exact congrArg Additive.ofMul (z.property.2 (v 0) (v 1) (v 2)).symm

def asCycle (z : brauerCycles F E) : cocycles Au 2 :=
  (cochainsComplex Au).cyclesMk (asCochain z) 3 (by simp) (asCochain_closed z)

theorem asCycle_ι (z : brauerCycles F E) :
    cocycleι Au 2 (asCycle z) = asCochain z :=
  (cochainsComplex Au).i_cyclesMk _ _ _ _

theorem asCycle_apply (z : brauerCycles F E) (v : Fin 2 → G) :
    cochainOf Au (cocycleι Au 2 (asCycle z)) v = Additive.ofMul (z.val (v 0) (v 1)) := by
  rw [asCycle_ι]
  rfl

theorem asCycle_mul (x y : brauerCycles F E) :
    asCycle (x*y) = asCycle x + asCycle y := by
  apply cocycleι_injective
  rw [map_add,asCycle_ι,asCycle_ι,asCycle_ι]
  apply cochainOf_injective
  rfl

theorem asCycle_zero (z : brauerCycles F E) :
    cohomologyπ Au 2 (asCycle z) = 0 ↔ z ∈ brauerBoundaries F E := by
  change ((cochainsComplex Au).homologyπ 2).hom (asCycle z) = 0 ↔ _
  rw [homologyπ_eq_zero_iff,CochainComplex.prev_nat_succ]
  have d (w : (cochainsComplex Au).X 1) (v : Fin 2 → G) :
      cochainOf Au (((cochainsComplex Au).d 1 2).hom w) v =
        (Au).ρ (v 0) (cochainOf Au w (fun _ => v 1)) - cochainOf Au w (fun _ => v 0 * v 1) +
          cochainOf Au w (fun _ => v 0) :=
    (congrFun (cochainOf_d (A:=Au) w) v).trans (inhomogeneousCochains_d_one_apply Au _ v)
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨fun g => (cochainOf Au w (fun _ => g) : Additive Eˣ).toMul,
      ((isLocallyConstant_cochainOf w).comp_continuous (show Continuous (fun g : G => fun _ : Fin 1 => g) from continuous_pi fun _ => continuous_id)).comp
        Additive.toMul,?_⟩
    intro g h
    have e := congrArg (fun c => cochainOf Au c ![g,h]) hw
    change cochainOf Au (((cochainsComplex Au).d 1 2).hom w) ![g,h] =
      cochainOf Au (cocycleι Au 2 (asCycle z)) ![g,h] at e
    rw [d,asCycle_apply] at e
    exact congrArg Additive.toMul e.symm
  · rintro ⟨f,hf,hz⟩
    refine ⟨mkCochain Au (fun v : Fin 1 → G => Additive.ofMul (f (v 0)))
      ((hf.comp_continuous (show Continuous (fun v : Fin 1 → G => v 0) from continuous_apply 0)).comp Additive.ofMul),?_⟩
    apply cochainOf_injective
    funext v
    change cochainOf Au (((cochainsComplex Au).d 1 2).hom _) v =
      cochainOf Au (cocycleι Au 2 (asCycle z)) v
    rw [d,asCycle_apply]
    exact congrArg Additive.ofMul (hz (v 0) (v 1)).symm

#print axioms asCycle_zero
end GlobalProof.FF.Brauer
end
