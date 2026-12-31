module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section


/-! The scalar degree-one square is a literal coboundary in odd
characteristic, and at two when the character lifts modulo four. -/

namespace LiftingAudit

private def lowBit (a : ZMod 4) : ZMod 2 := a.val
private def highBit (a : ZMod 4) : ZMod 2 := ((a.val / 2 : ℕ) : ZMod 2)

private theorem add_highBit : ∀ a b : ZMod 4,
    highBit b - highBit (a + b) + highBit a = lowBit a * lowBit b := by decide

variable {G : Type} [Group G] [TopologicalSpace G]

theorem dyadic_character_square_primitive
    (χ : G → ZMod 4) (hχ : IsLocallyConstant χ) (χadd : ∀ g h, χ (g * h) = χ g + χ h)
    (a : G → ZMod 2) (ha : ∀ g, a g = ((χ g).val : ZMod 2)) :
    ∃ b : G → ZMod 2, IsLocallyConstant b ∧ ∀ g h, b h - b (g * h) + b g = a g * a h := by
  refine ⟨highBit ∘ χ, hχ.comp highBit, fun g h => ?_⟩
  change highBit (χ h) - highBit (χ (g * h)) + highBit (χ g) = a g * a h
  rw [χadd, ha, ha]
  exact add_highBit (χ g) (χ h)

theorem odd_character_square_primitive {p : ℕ} [Fact p.Prime] (h₂ : (2 : ZMod p) ≠ 0)
    (a : G → ZMod p) (ha : IsLocallyConstant a) (hadd : ∀ g h, a (g * h) = a g + a h) :
    ∃ b : G → ZMod p, IsLocallyConstant b ∧ ∀ g h, b h - b (g * h) + b g = a g * a h := by
  let q (x : ZMod p) := -x ^ 2 / (2 : ZMod p)
  refine ⟨q ∘ a, ha.comp q, fun g h => ?_⟩
  change q (a h) - q (a (g * h)) + q (a g) = a g * a h
  rw [hadd]
  unfold q
  field_simp [h₂]
  ring

#print axioms dyadic_character_square_primitive
#print axioms odd_character_square_primitive

end LiftingAudit
