module

public import MarkedCharacterSquareCup
public import SeedKummerCupNormalizedSign

@[expose] public section


/-! Compare the cochain-level Kummer sign with the actual continuous
scalar cup and the coefficient map defined by the chosen root of unity. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2400000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  (n : ℕ) [NeZero n] (ζ : Ωˣ) (hζ : ζ ^ n = 1)

private def markedRootHom : ZMod n →+ Additive Ωˣ :=
  ZMod.lift n ⟨zmultiplesHom (Additive Ωˣ) (Additive.ofMul ζ), by
    change (n : ℤ) • Additive.ofMul ζ = 0
    rw [natCast_zsmul, ← ofMul_pow, hζ]
    rfl⟩

private theorem markedRootHom_apply (a : ZMod n) :
    markedRootHom n ζ hζ a = Additive.ofMul (ζ ^ a.val) := by
  let m : ℤ := a.val
  have hm : (m : ZMod n) = a := by
    dsimp [m]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc
    _ = markedRootHom n ζ hζ (m : ZMod n) := congrArg (markedRootHom n ζ hζ) hm.symm
    _ = m • Additive.ofMul ζ := ZMod.lift_coe n _ m
    _ = _ := by rw [show m = (a.val : ℤ) from rfl, natCast_zsmul, ← ofMul_pow]

local notation "G" => Gal(Ω / K)
local notation "Scalars" => zmodRep.{0} (G) n
local notation "Units" => galUnits.{0} K Ω

variable (hfix : ∀ g : G, g (ζ : Ω) = (ζ : Ω))

def markedRootRepHom : (Scalars) ⟶ (Units) :=
  let f : (Scalars) →+ (Units) := (markedRootHom n ζ hζ).comp (AddEquiv.ulift : ULift.{0} (ZMod n) ≃+ ZMod n).toAddMonoidHom
  Rep.ofHom ⟨{
    toFun := f
    map_add' := map_add f
    map_smul' := fun a x => by cases a with | up k => exact map_zsmul f k x }, fun g => by
      apply LinearMap.ext
      intro x
      change markedRootHom n ζ hζ x.down = (Units).ρ g (markedRootHom n ζ hζ x.down)
      rw [markedRootHom_apply]
      apply Additive.toMul.injective
      apply Units.ext
      change (ζ : Ω) ^ x.down.val = g ((ζ : Ω) ^ x.down.val)
      rw [map_pow, hfix]⟩

theorem markedRootRepHom_apply (a : ZMod n) :
    (markedRootRepHom (K := K) n ζ hζ hfix).hom (ULift.up a) = Additive.ofMul (ζ ^ a.val) :=
  markedRootHom_apply n ζ hζ a

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem markedScalarCup_localKummer_invariant (y : Ωˣ) (a : Kˣ) (ha : ord (a : K) = 1)
    (hy : (y : Ω) ^ n = algebraMap K Ω a)
    (t u : cocycles (Scalars) 1)
    (ht : ∀ g : G, g (y : Ω) = (ζ : Ω) ^ (zmodCocycleHom t g).val * y)
    (hu : ∀ g : G, unramifiedDegree K Ω g = Multiplicative.ofAdd 1 → zmodCocycleHom u g = 1) :
    brauerInv K Ω (cohomologyMap (markedRootRepHom n ζ hζ hfix) 2
      (markedScalarCup n (cohomologyπ _ 1 t) (cohomologyπ _ 1 u))) = -zmodToQZ n 1 := by
  rw [markedScalarCup, cupPairing_cohomologyπ, cohomologyMap_cohomologyπ]
  refine GlobalTheory.CompanionTheory.KummerCupInv.inv_kummerCup K Ω n ζ y a hζ ha hy
    (zmodCocycleHom t) (zmodCocycleHom u) ht (zmodCocycleHom_mul u)
    (isLocallyConstant_zmodCocycleHom u).continuous hu _ (fun s => ?_)
  rw [cochainOf_cocycleι_cyclesMap]
  simp only [cochainOf_cocycleι_cyclesMap_cupCocycles]
  have e₀ : (fun i : Fin 1 => s ⟨i, by omega⟩) = ![s 0] := by
    funext i
    fin_cases i
    rfl
  have e₁ : (fun i : Fin 1 => s ⟨1 + i, by omega⟩) = ![s 1] := by
    funext i
    fin_cases i
    rfl
  rw [e₀, e₁]
  have he := ULift.up_down (cochainOf (Scalars) (cocycleι (Scalars) 1 t) ![s 0])
  nth_rw 1 [← he]
  rw [zmodMulPairing_tmul]
  have hprod : ((ZMod.cast (zmodCocycleHom t (s 0)) : ℤ) •
      (ULift.up (zmodCocycleHom u (s 1)) : (Scalars))) =
        ULift.up (zmodCocycleHom t (s 0) * zmodCocycleHom u (s 1)) := by
    apply ULift.ext
    change (ZMod.cast (zmodCocycleHom t (s 0)) : ℤ) • zmodCocycleHom u (s 1) = _
    rw [zsmul_eq_mul, ZMod.intCast_zmod_cast]
  change (markedRootRepHom n ζ hζ hfix).hom ((ZMod.cast (zmodCocycleHom t (s 0)) : ℤ) •
    (ULift.up (zmodCocycleHom u (s 1)) : (Scalars))) = _
  rw [hprod, markedRootRepHom_apply]

#print axioms markedRootRepHom_apply
#print axioms markedScalarCup_localKummer_invariant

end LiftingAudit
