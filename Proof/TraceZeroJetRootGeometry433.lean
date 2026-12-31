module

public import TraceZeroJetShearParts433
public import Mathlib.Tactic.NoncommRing

@[expose] public section


/-! The literal dual-number bracket and the conjugation by a full
matrix shear. This transports a root centralizer to the centralizer
of its actual jet root. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Jet" => sl × sl
local notation "br" => traceZeroMatBracket433
local notation "B[" X "," Y "]" => (X * Y - Y * X)

def traceZeroMatrixBracketLeft433 (A : Mat) (X : sl) : sl :=
  ⟨B[A, X.1], by
    change (B[A, X.1]).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A X.1, sub_self]⟩

def traceZeroFullJetShear433 (A : Mat) (x : Jet) : Jet :=
  (x.1, x.2 + traceZeroMatrixBracketLeft433 A x.1)

def traceZeroJetBracket433 (x y : Jet) : Jet :=
  (br x.1 y.1, br x.1 y.2 + br x.2 y.1)

omit [DecidableEq I] in
theorem traceZeroFullJetShear_is_shear433 (A : sl) (x : Jet) :
    traceZeroFullJetShear433 A.1 x = traceZeroJetShear433 A x := rfl

omit [DecidableEq I] in
theorem traceZeroFullJetShear_inverse433 (A : Mat) (x : Jet) :
    traceZeroFullJetShear433 (-A) (traceZeroFullJetShear433 A x) = x := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change x.2.1 + B[A, x.1.1] + B[-A, x.1.1] = x.2.1
    noncomm_ring

theorem traceZeroFullJetShear_bracket433 (A : Mat) (x y : Jet) :
    traceZeroJetBracket433 (traceZeroFullJetShear433 A x) (traceZeroFullJetShear433 A y) =
      traceZeroFullJetShear433 A (traceZeroJetBracket433 x y) := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change B[x.1.1, y.2.1 + B[A, y.1.1]] + B[x.2.1 + B[A, x.1.1], y.1.1] =
      (B[x.1.1, y.2.1] + B[x.2.1, y.1.1]) + B[A, B[x.1.1, y.1.1]]
    noncomm_ring

omit [DecidableEq I] in
theorem traceZeroFullJetShear_zero433 (A : Mat) : traceZeroFullJetShear433 A (0 : Jet) = 0 := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (0 : Mat) + B[A, 0] = 0
    rw [Matrix.mul_zero, Matrix.zero_mul, sub_self, add_zero]

theorem traceZeroFullJetShear_centralizes_iff433 (A : Mat) (x y : Jet) :
    traceZeroJetBracket433 (traceZeroFullJetShear433 A x) (traceZeroFullJetShear433 A y) = 0 ↔
      traceZeroJetBracket433 x y = 0 := by
  rw [traceZeroFullJetShear_bracket433]
  constructor
  · intro h
    have h' := congrArg (traceZeroFullJetShear433 (-A)) h
    rw [traceZeroFullJetShear_inverse433, traceZeroFullJetShear_zero433] at h'
    exact h'
  · intro h
    rw [h, traceZeroFullJetShear_zero433]

def traceZeroJetRoot433 (N : sl) (A : Mat) : Jet :=
  (N, traceZeroMatrixBracketLeft433 A N)

omit [DecidableEq I] in
theorem traceZeroJetRoot_eq_shear433 (N : sl) (A : Mat) :
    traceZeroJetRoot433 N A = traceZeroFullJetShear433 A (N, 0) := by
  simp [traceZeroJetRoot433, traceZeroFullJetShear433]

omit [DecidableEq I] in
theorem traceZeroJetBracket_plainRoot_eq_zero_iff433 (N : sl) (y : Jet) :
    traceZeroJetBracket433 (N, 0) y = 0 ↔
      N.1 * y.1.1 = y.1.1 * N.1 ∧ N.1 * y.2.1 = y.2.1 * N.1 := by
  have hzero : br (0 : sl) y.1 = 0 := by
    apply Subtype.ext
    change B[0, y.1.1] = 0
    rw [Matrix.mul_zero, Matrix.zero_mul, sub_self]
  change (br N y.1, br N y.2 + br 0 y.1) = ((0 : sl), (0 : sl)) ↔ _
  rw [hzero, add_zero, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrArg Subtype.val h.1), sub_eq_zero.mp (congrArg Subtype.val h.2)⟩
  · intro h
    exact ⟨Subtype.ext (sub_eq_zero.mpr h.1), Subtype.ext (sub_eq_zero.mpr h.2)⟩

#print axioms traceZeroFullJetShear_bracket433
#print axioms traceZeroFullJetShear_centralizes_iff433
#print axioms traceZeroJetBracket_plainRoot_eq_zero_iff433

end LiftingAudit
