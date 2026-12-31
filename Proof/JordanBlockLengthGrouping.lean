module

public import ActualJordanShiftInBlocks

@[expose] public section


noncomputable section
set_option maxHeartbeats 10500000
set_option synthInstance.maxHeartbeats 650000

namespace LiftingCharZero.TameJordan

open TameJordanCentralizerDet

variable {B : Type*} [Fintype B] {n : ℕ} (len : B → ℕ)

/-- Multiplicity of each positive length in the actual finite block
family. Empty polynomial factors contribute no basis vectors. -/
def jordanMultiplicity (j : Fin n) := Fintype.card {b : B // len b = j.val + 1}

private def lengthFiberEquiv (j : Fin n) : {b : B // len b = j.val + 1} ≃ Fin (jordanMultiplicity len j) :=
  Fintype.equivFin _

/-- Read the original Jordan block of a regrouped coordinate. -/
def regroupedOriginalBlock (x : Index (jordanMultiplicity (n := n) len)) : B :=
  ((lengthFiberEquiv len x.1.1).symm x.2).1

private theorem regroupedCoordinates_injective {x y : Index (jordanMultiplicity (n := n) len)}
    (hsize : x.1.1 = y.1.1) (hexp : x.1.2.val = y.1.2.val)
    (hblock : regroupedOriginalBlock len x = regroupedOriginalBlock len y) : x = y := by
  rcases x with ⟨⟨j,a⟩,b⟩
  rcases y with ⟨⟨l,c⟩,d⟩
  change j = l at hsize
  subst l
  change a.val = c.val at hexp
  have hac : a = c := Fin.ext hexp
  subst c
  have hbd : b = d := (lengthFiberEquiv len j).symm.injective (Subtype.ext hblock)
  subst d
  rfl

variable (hlen : ∀ b, len b ≤ n)

private def positiveLengthIndex (x : JordanMonomials len) : Fin n :=
  ⟨len x.1 - 1, by have h := x.2.isLt; have h' := hlen x.1; omega⟩

omit [Fintype B] in
private theorem positiveLengthIndex_length (x : JordanMonomials len) :
    (positiveLengthIndex len hlen x).val + 1 = len x.1 := by
  change (len x.1 - 1) + 1 = len x.1
  have h := x.2.isLt
  omega

private def groupCoordinate (x : JordanMonomials len) : Index (jordanMultiplicity (n := n) len) :=
  let j := positiveLengthIndex len hlen x
  let hj := positiveLengthIndex_length len hlen x
  ⟨⟨j,Fin.cast hj.symm x.2⟩, lengthFiberEquiv len j ⟨x.1,hj.symm⟩⟩

private theorem groupCoordinate_exponent (x : JordanMonomials len) :
    (groupCoordinate len hlen x).1.2.val = x.2.val := rfl

private theorem groupCoordinate_block (x : JordanMonomials len) :
    regroupedOriginalBlock len (groupCoordinate len hlen x) = x.1 := by
  change ((lengthFiberEquiv len (positiveLengthIndex len hlen x)).symm
    (lengthFiberEquiv len (positiveLengthIndex len hlen x) ⟨x.1, _⟩)).1 = x.1
  rw [Equiv.symm_apply_apply]

/-- Regroup actual monomial coordinates by length and copy, retaining
the original block tag and original exponent. -/
def jordanBlockLengthGrouping : JordanMonomials len ≃ Index (jordanMultiplicity (n := n) len) :=
  Equiv.ofBijective (groupCoordinate len hlen) (by
    constructor
    · intro x y he
      have hblock : x.1 = y.1 := by
        simpa only [groupCoordinate_block] using congrArg (regroupedOriginalBlock len) he
      have hexp : x.2.val = y.2.val := by
        simpa only [groupCoordinate_exponent] using congrArg (fun z => z.1.2.val) he
      rcases x with ⟨a,i⟩
      rcases y with ⟨b,j⟩
      change a = b at hblock
      subst b
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hexp))
    · intro y
      let z := (lengthFiberEquiv len y.1.1).symm y.2
      let x : JordanMonomials len := ⟨z.1, Fin.cast z.2.symm y.1.2⟩
      refine ⟨x, regroupedCoordinates_injective len ?_ ?_ ?_⟩
      · apply Fin.ext
        change len z.1 - 1 = y.1.1.val
        rw [z.2, Nat.add_sub_cancel]
      · rw [groupCoordinate_exponent]
        rfl
      · rw [groupCoordinate_block]
        rfl)

theorem jordanBlockLengthGrouping_exponent (x : JordanMonomials len) :
    (jordanBlockLengthGrouping len hlen x).1.2.val = x.2.val :=
  groupCoordinate_exponent len hlen x

theorem jordanBlockLengthGrouping_originalBlock (x : JordanMonomials len) :
    regroupedOriginalBlock len (jordanBlockLengthGrouping len hlen x) = x.1 :=
  groupCoordinate_block len hlen x

theorem jordanBlockLengthGrouping_length (x : JordanMonomials len) :
    (jordanBlockLengthGrouping len hlen x).1.1.val + 1 = len x.1 :=
  positiveLengthIndex_length len hlen x

theorem regroupedOriginalBlock_length (x : Index (jordanMultiplicity (n := n) len)) :
    len (regroupedOriginalBlock len x) = x.1.1.val + 1 :=
  ((lengthFiberEquiv len x.1.1).symm x.2).2

theorem eq_of_regrouped_block_and_exponent {x y : Index (jordanMultiplicity (n := n) len)}
    (hblock : regroupedOriginalBlock len x = regroupedOriginalBlock len y)
    (hexp : x.1.2.val = y.1.2.val) : x = y := by
  apply regroupedCoordinates_injective len _ hexp hblock
  apply Fin.ext
  exact Nat.add_right_cancel ((regroupedOriginalBlock_length len x).symm.trans
    ((congrArg len hblock).trans (regroupedOriginalBlock_length len y)))

#print axioms jordanBlockLengthGrouping
#print axioms jordanBlockLengthGrouping_exponent
#print axioms jordanBlockLengthGrouping_originalBlock
#print axioms jordanBlockLengthGrouping_length
#print axioms eq_of_regrouped_block_and_exponent

end LiftingCharZero.TameJordan
