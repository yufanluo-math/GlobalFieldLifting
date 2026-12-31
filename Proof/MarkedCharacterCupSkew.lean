module

public import MarkedCharacterSquareCup

@[expose] public section


/-! The two orders of the marked scalar cup differ by a sign.  This is
the literal continuous-cochain calculation in every characteristic. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option hygiene false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)

local notation "A" => zmodRep.{0} G n

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem markedScalar_ann (x : A) : n • x = 0 := by
  apply ULift.ext
  change n • x.down = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

local notation "μ" => zmodMulPairing n (A) (markedScalar_ann n)
local notation "h₁" => (show 1 + 1 = 2 from rfl)
local notation "κ" z:max w:max => HomologicalComplex.cyclesMap (cochainsMap (μ)) 2 (cupCocycles h₁ z w)

private theorem markedCharacter_cup_value (z w : cocycles (A) 1) (g j : G) :
    cochainOf (A) (cocycleι (A) 2 (κ z w)) ![g, j] =
      ULift.up (zmodCocycleHom z g * zmodCocycleHom w j) := by
  rw [cochainOf_cocycleι_cyclesMap_cupCocycles]
  have e₀ : (fun i : Fin 1 => (![g, j] : Fin 2 → G) ⟨i, by omega⟩) = ![g] := by
    funext i
    fin_cases i
    rfl
  have e₁ : (fun i : Fin 1 => (![g, j] : Fin 2 → G) ⟨1 + i, by omega⟩) = ![j] := by
    funext i
    fin_cases i
    rfl
  rw [e₀, e₁]
  change (μ).hom
    ((ULift.up (zmodCocycleHom z g) : A) ⊗ₜ[ULift.{0} ℤ] (ULift.up (zmodCocycleHom w j) : A)) = _
  rw [zmodMulPairing_tmul]
  apply ULift.ext
  change (ZMod.cast (zmodCocycleHom z g) : ℤ) • zmodCocycleHom w j = _
  rw [zsmul_eq_mul, ZMod.intCast_zmod_cast]

theorem markedCharacter_cup_skew (x y : cohomology (A) 1) :
    markedScalarCup n x y + markedScalarCup n y x = 0 := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective (A) 1 x
  obtain ⟨w, rfl⟩ := cohomologyπ_surjective (A) 1 y
  change cupPairing (μ) h₁ (cohomologyπ _ 1 z) (cohomologyπ _ 1 w) +
    cupPairing (μ) h₁ (cohomologyπ _ 1 w) (cohomologyπ _ 1 z) = 0
  rw [cupPairing_cohomologyπ, cupPairing_cohomologyπ, ← map_add]
  apply (cohomologyπ_two_eq_zero_iff _ _).2
  let a := zmodCocycleHom z
  let b := zmodCocycleHom w
  let f : G → A := fun g => ULift.up (-(a g * b g))
  have hf : IsLocallyConstant f :=
    ((isLocallyConstant_zmodCocycleHom z).prodMk (isLocallyConstant_zmodCocycleHom w)).comp
      (fun x : ZMod n × ZMod n => ULift.up (-(x.1 * x.2)))
  refine ⟨f, hf, fun g j => ?_⟩
  rw [map_add, cochainOf_add, Pi.add_apply, markedCharacter_cup_value, markedCharacter_cup_value]
  apply ULift.ext
  change a g * b j + b g * a j = -(a j * b j) - -(a (g * j) * b (g * j)) + -(a g * b g)
  rw [show a (g * j) = a g + a j from zmodCocycleHom_mul z g j,
    show b (g * j) = b g + b j from zmodCocycleHom_mul w g j]
  ring

#print axioms markedCharacter_cup_skew

end LiftingAudit
