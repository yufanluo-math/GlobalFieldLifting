module

public import TraceZeroJetRootGeometry433
public import TraceZeroAlternatingScalar433

@[expose] public section


/-! The scalar cross term in the original two-layer module is
invariant under all matrix shears and vanishes on the actual jet-root
centralizer tests. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Jet" => sl × sl
local notation "Tr" => Algebra.trace P k
local notation "B[" X "," Y "]" => (X * Y - Y * X)

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

def traceZeroJetTraceCross433 (c : k) (x y : Jet) : P :=
  Tr (c * (x.1.1 * y.2.1 + x.2.1 * y.1.1).trace)

omit [DecidableEq I] in
theorem traceZeroJetTraceCross_alternating433 (c : k) (h : (2 : k) = 0 ∨ c = 0) (x : Jet) :
    traceZeroJetTraceCross433 p c x x = 0 := by
  unfold traceZeroJetTraceCross433
  rcases h with h₂ | hc
  · rw [Matrix.trace_add, Matrix.trace_mul_comm x.2.1 x.1.1, ← two_mul, h₂, zero_mul, mul_zero,
      map_zero]
  · rw [hc, zero_mul, map_zero]

omit [Fact (Nat.Prime p)] in
theorem traceZeroJetTraceCross_shear433 (c : k) (A : Mat) (x y : Jet) :
    traceZeroJetTraceCross433 p c (traceZeroFullJetShear433 A x) (traceZeroFullJetShear433 A y) =
      traceZeroJetTraceCross433 p c x y := by
  unfold traceZeroJetTraceCross433
  change Tr (c * (x.1.1 * (y.2.1 + B[A, y.1.1]) +
      (x.2.1 + B[A, x.1.1]) * y.1.1).trace) = _
  have hm : x.1.1 * (y.2.1 + B[A, y.1.1]) + (x.2.1 + B[A, x.1.1]) * y.1.1 =
      x.1.1 * y.2.1 + x.2.1 * y.1.1 + B[A, x.1.1 * y.1.1] := by
    noncomm_ring
  rw [hm, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm A, sub_self, add_zero]

theorem traceZeroJetTraceCross_root_test433 (c : k) (h : (2 : k) = 0 ∨ c = 0)
    (N : sl) (hN : N.1 * N.1 = 0) (A : Mat) (y : Jet)
    (hy : traceZeroJetBracket433 (traceZeroJetRoot433 N A) y = 0) :
    traceZeroJetTraceCross433 p c (traceZeroJetRoot433 N A) y = 0 := by
  let z := traceZeroFullJetShear433 (-A) y
  have hz : traceZeroFullJetShear433 A z = y := by
    simpa only [neg_neg] using traceZeroFullJetShear_inverse433 (-A) y
  rw [traceZeroJetRoot_eq_shear433, ← hz] at hy ⊢
  rw [traceZeroJetTraceCross_shear433]
  have hnz := (traceZeroFullJetShear_centralizes_iff433 A (N, 0) z).mp hy
  have hc := (traceZeroJetBracket_plainRoot_eq_zero_iff433 N z).mp hnz
  unfold traceZeroJetTraceCross433
  change Tr (c * (N.1 * z.2.1 + (0 : Mat) * z.1.1).trace) = 0
  rw [Matrix.zero_mul, add_zero]
  rcases h with h₂ | hcz
  · have hs := traceZero_square_trace433 h₂ (N.1 * z.2.1)
    rw [traceZero_commuting_squareZero_mul_square433 _ _ hN hc.2.symm, Matrix.trace_zero] at hs
    rw [sq_eq_zero_iff.mp hs.symm, mul_zero, map_zero]
  · rw [hcz, zero_mul, map_zero]

#print axioms traceZeroJetTraceCross_alternating433
#print axioms traceZeroJetTraceCross_shear433
#print axioms traceZeroJetTraceCross_root_test433

end LiftingAudit
