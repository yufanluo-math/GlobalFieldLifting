module

public import MarkedCharacterSquarePrimitive
public import GroundTheory.ProfiniteCohomology.LocalTateDuality.Bockstein
public import GroundTheory.ProfiniteCohomology.PoincareDuality.Induced

@[expose] public section


/-! The actual continuous-cohomology cup classes of the normalized
scalar characters have zero square under the checked conditions. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1300000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem markedZModRep_ann (n : ℕ) (x : zmodRep.{0} G n) : n • x = 0 := by
  apply ULift.ext
  change n • x.down = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The cup product pairing on the trivial `ZMod n` coefficient. -/
abbrev markedScalarCup (n : ℕ) :=
  cupPairing (zmodMulPairing n (zmodRep.{0} G n) (markedZModRep_ann n)) (show 1 + 1 = 2 from rfl)

private theorem markedCharacter_cup_square_of_primitive {n : ℕ}
    (z : cocycles (zmodRep.{0} G n) 1) (b : G → ZMod n) (hb : IsLocallyConstant b)
    (h : ∀ g j, b j - b (g * j) + b g = zmodCocycleHom z g * zmodCocycleHom z j) :
    markedScalarCup n (cohomologyπ _ 1 z) (cohomologyπ _ 1 z) = 0 := by
  rw [markedScalarCup, cupPairing_cohomologyπ]
  apply (cohomologyπ_two_eq_zero_iff _ _).2
  refine ⟨ULift.up ∘ b, hb.comp ULift.up, fun g j => ?_⟩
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
  change (zmodMulPairing n (zmodRep.{0} G n) (markedZModRep_ann n)).hom
    ((ULift.up (zmodCocycleHom z g) : zmodRep.{0} G n) ⊗ₜ[ULift.{0} ℤ]
      (ULift.up (zmodCocycleHom z j) : zmodRep.{0} G n)) = ULift.up (b j - b (g * j) + b g)
  rw [zmodMulPairing_tmul]
  apply ULift.ext
  change (ZMod.cast (zmodCocycleHom z g) : ℤ) • zmodCocycleHom z j = b j - b (g * j) + b g
  rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, h]

theorem markedCharacter_cup_square_modFour
    (z : cocycles (zmodRep.{0} G 2) 1)
    (χ : G → ZMod 4) (hχ : IsLocallyConstant χ) (χadd : ∀ g h, χ (g * h) = χ g + χ h)
    (hz : ∀ g, zmodCocycleHom z g = ((χ g).val : ZMod 2)) :
    markedScalarCup 2 (cohomologyπ _ 1 z) (cohomologyπ _ 1 z) = 0 := by
  obtain ⟨b, hb, he⟩ := dyadic_character_square_primitive χ hχ χadd (zmodCocycleHom z) hz
  exact markedCharacter_cup_square_of_primitive z b hb he

theorem markedCharacter_cup_square_odd {p : ℕ} [Fact p.Prime]
    (h₂ : (2 : ZMod p) ≠ 0) (z : cocycles (zmodRep.{0} G p) 1) :
    markedScalarCup p (cohomologyπ _ 1 z) (cohomologyπ _ 1 z) = 0 := by
  obtain ⟨b, hb, he⟩ := odd_character_square_primitive h₂ (zmodCocycleHom z)
    (isLocallyConstant_zmodCocycleHom z) (zmodCocycleHom_mul z)
  exact markedCharacter_cup_square_of_primitive z b hb he

#print axioms markedCharacter_cup_square_modFour
#print axioms markedCharacter_cup_square_odd

end LiftingAudit
