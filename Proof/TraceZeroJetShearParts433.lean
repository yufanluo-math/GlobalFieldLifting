module

public import TraceZeroOddShearCross433
public import TraceZeroDerivedAdditive433
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Tactic.Abel

@[expose] public section


/-! On the original two-layer trace-zero space, shear invariance
annihilates the bottom-bottom term and gives the cross-pairing identity. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {k I P : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "br" => traceZeroMatBracket433

def traceZeroJetShear433 (a : sl) (x : sl × sl) : sl × sl :=
  (x.1, x.2 + br a x.1)

omit [DecidableEq I] in
private theorem traceZero_bracket_zero_right433 (a : sl) : br a 0 = 0 := by
  apply Subtype.ext
  change (a : Mat) * 0 - 0 * (a : Mat) = 0
  rw [mul_zero, zero_mul, sub_zero]

theorem traceZeroMatBracket_closure_eq_top433 [Nonempty I]
    (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0) :
    AddSubgroup.closure (Set.range fun xy : sl × sl => br xy.1 xy.2) = ⊤ := by
  let j : sl →+ Mat := (sl).subtype.toAddMonoidHom
  let S : Set sl := Set.range fun xy : sl × sl => br xy.1 xy.2
  have hset : j '' S = traceZeroMatrixBrackets I k := by
    ext Z
    constructor
    · rintro ⟨_, ⟨⟨X, Y⟩, rfl⟩, rfl⟩
      exact ⟨X, Y, X.property, Y.property, rfl⟩
    · rintro ⟨X, Y, hX, hY, rfl⟩
      exact ⟨br ⟨X, hX⟩ ⟨Y, hY⟩, ⟨(⟨X, hX⟩, ⟨Y, hY⟩), rfl⟩, rfl⟩
  apply le_antisymm le_top
  intro X _
  have hX : j X ∈ AddSubgroup.closure (j '' S) := by
    rw [hset, traceZeroMatrixBrackets_additive_span433 hrank]
    exact X.property
  rw [← AddMonoidHom.map_closure] at hX
  obtain ⟨Y, hY, hYX⟩ := hX
  exact (Subtype.ext hYX : Y = X) ▸ hY

variable [AddCommGroup P]

local notation "Jet" => sl × sl

theorem traceZeroJetShearParts433 [Nonempty I]
    (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0)
    (β : Jet →+ Jet →+ P)
    (hAlt : ∀ x : Jet, β x x = 0)
    (hInv : ∀ (a : sl) (x y : Jet),
      β (traceZeroJetShear433 a x) (traceZeroJetShear433 a y) = β x y) :
    (∀ X Y : sl, β (0, X) (0, Y) = 0) ∧
      ∀ a X Y : sl, β (X, 0) (0, br a Y) = β (Y, 0) (0, br a X) := by
  have hskew (x y : Jet) : β x y = -β y x := by
    apply eq_neg_iff_add_eq_zero.mpr
    have h := hAlt (x + y)
    simpa only [map_add, AddMonoidHom.add_apply, hAlt x, hAlt y, add_zero, zero_add,
      add_comm (β y x) (β x y)] using h
  have hbr (a X Y : sl) : β (0, X) (0, br a Y) = 0 := by
    have h := hInv a (0, X) (Y, 0)
    change β (0, X + br a 0) (Y, 0 + br a Y) = β (0, X) (Y, 0) at h
    rw [traceZero_bracket_zero_right433, add_zero, zero_add,
      show (Y, br a Y) = (Y, 0) + (0, br a Y) by simp, map_add] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have hbb (X Y : sl) : β (0, X) (0, Y) = 0 := by
    let f : sl →+ P := (β (0, X)).comp (AddMonoidHom.inr sl sl)
    have hsub : (Set.range fun xy : sl × sl => br xy.1 xy.2) ⊆ f.ker := by
      rintro _ ⟨⟨a, y⟩, rfl⟩
      exact hbr a X y
    have h := (AddSubgroup.closure_le f.ker).mpr hsub
    rw [traceZeroMatBracket_closure_eq_top433 hrank] at h
    exact h (show Y ∈ (⊤ : AddSubgroup sl) from trivial)
  refine ⟨hbb, ?_⟩
  intro a X Y
  have h := hInv a (X, 0) (Y, 0)
  change β (X, 0 + br a X) (Y, 0 + br a Y) = β (X, 0) (Y, 0) at h
  simp only [zero_add] at h
  rw [show (X, br a X) = (X, 0) + (0, br a X) by simp,
    show (Y, br a Y) = (Y, 0) + (0, br a Y) by simp] at h
  simp only [map_add, AddMonoidHom.add_apply, hbb, add_zero] at h
  have hz : β (X, 0) (0, br a Y) + β (0, br a X) (Y, 0) = 0 := by
    apply add_left_cancel (a := β (X, 0) (Y, 0))
    simpa only [add_assoc, add_zero, add_comm (β (0, br a X) (Y, 0)) (β (X, 0) (0, br a Y))]
      using h
  rw [hskew (0, br a X) (Y, 0), ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

#print axioms traceZeroMatBracket_closure_eq_top433
#print axioms traceZeroJetShearParts433

end LiftingAudit
