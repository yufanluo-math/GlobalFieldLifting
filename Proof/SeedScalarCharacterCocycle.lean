module

public import MarkedCharacterSquareCup
public import LocalUnramifiedScalarCoordinate

@[expose] public section


/-! Literal continuous scalar characters as native cohomology cocycles,
including the normalized unramified character. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1

section Character

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}

def seedScalarCocycleOfCharacter (a : G → ZMod n) (ha : IsLocallyConstant a)
    (hmul : ∀ g h, a (g * h) = a g + a h) : cocycles (zmodRep.{0} G n) 1 :=
  cocyclesOneOfHom (zmodRep.{0} G n) (fun _ _ => rfl) (ULift.up ∘ a) (ha.comp ULift.up)
    (fun g h => congrArg ULift.up (hmul g h))

theorem seedScalarCocycleOfCharacter_value (a : G → ZMod n) (ha : IsLocallyConstant a)
    (hmul : ∀ g h, a (g * h) = a g + a h) (g : G) :
    zmodCocycleHom (seedScalarCocycleOfCharacter a ha hmul) g = a g := by
  exact congrArg ULift.down
    (cochainOf_cocyclesOneOfHom (zmodRep.{0} G n) (fun _ _ => rfl)
      (ULift.up ∘ a) (ha.comp ULift.up) (fun g h => congrArg ULift.up (hmul g h)) ![g])

end Character

section Local

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

def seedUnramifiedScalarCocycle (n : ℕ+) : cocycles (zmodRep.{0} Gal(Ω / K) n) 1 :=
  seedScalarCocycleOfCharacter (localUnramifiedScalar n)
    (localUnramifiedScalar_locallyConstant n) (localUnramifiedScalar_mul n)

theorem seedUnramifiedScalarCocycle_value (n : ℕ+) (g : Gal(Ω / K)) :
    zmodCocycleHom (seedUnramifiedScalarCocycle n) g = localUnramifiedScalar n g :=
  seedScalarCocycleOfCharacter_value _ _ _ g

theorem seedUnramifiedScalarCocycle_frobenius (n : ℕ+) (g : Gal(Ω / K))
    (hg : unramifiedDegree K Ω g = Multiplicative.ofAdd 1) :
    zmodCocycleHom (seedUnramifiedScalarCocycle n) g = 1 := by
  rw [seedUnramifiedScalarCocycle_value, localUnramifiedScalar_frobenius n g hg]

theorem seedUnramifiedScalarCocycle_inertia (n : ℕ+) (g : Gal(Ω / K))
    (hg : g ∈ inertiaGroup K Ω) : zmodCocycleHom (seedUnramifiedScalarCocycle n) g = 0 := by
  rw [seedUnramifiedScalarCocycle_value, localUnramifiedScalar_inertia n g hg]

private theorem seedLocalScalar_four_to_two (g : Gal(Ω / K)) :
    localUnramifiedScalar (2 : ℕ+) g =
      ((localUnramifiedScalar (4 : ℕ+) g).val : ZMod ((2 : ℕ+) : ℕ)) := by
  unfold localUnramifiedScalar
  let h : ((2 : ℕ+) : ℕ) ∣ (4 : ℕ+) := by decide
  let x := Multiplicative.toAdd (unramifiedDegree K Ω g)
  have e : ZMod.castHom h (ZMod ((2 : ℕ+) : ℕ)) (ProfiniteInteger.proj (4 : ℕ+) x) =
      ProfiniteInteger.proj (2 : ℕ+) x :=
    @ProfiniteInteger.castHom_proj (2 : ℕ+) (4 : ℕ+) h x
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at e
  exact e.symm

theorem seedUnramifiedScalarCocycle_square_two :
    let u : cocycles (zmodRep.{0} Gal(Ω / K) 2) 1 := seedUnramifiedScalarCocycle (2 : ℕ+)
    markedScalarCup 2 (cohomologyπ _ 1 u) (cohomologyπ _ 1 u) = 0 := by
  dsimp only
  refine markedCharacter_cup_square_modFour (seedUnramifiedScalarCocycle (2 : ℕ+))
    (localUnramifiedScalar (4 : ℕ+)) (localUnramifiedScalar_locallyConstant (4 : ℕ+))
    (localUnramifiedScalar_mul (4 : ℕ+)) (fun g => ?_)
  exact (seedUnramifiedScalarCocycle_value (2 : ℕ+) g).trans (seedLocalScalar_four_to_two g)

end Local

#print axioms seedScalarCocycleOfCharacter_value
#print axioms seedUnramifiedScalarCocycle_frobenius
#print axioms seedUnramifiedScalarCocycle_square_two

end LiftingAudit
