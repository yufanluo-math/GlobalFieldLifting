module

public import TraceZeroPrimePairing433
public import TraceZeroSquareSpan433

@[expose] public section


/-! Alternation forces the scalar coefficient to vanish in odd
characteristic. In characteristic two the unmodified trace term is
alternating and vanishes on the manuscript's root-centralizer tests. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

theorem traceZero_offDiagonalPairSquare_trace433 (i j : I) (hij : i ≠ j) (a : k) :
    let X : Mat := Matrix.single i j 1 + Matrix.single j i a
    (X * X).trace = 2 * a := by
  dsimp only
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.single_mul_single_of_ne (1 : k) i j i hij.symm 1,
    Matrix.single_mul_single_of_ne a j i j hij a,
    Matrix.single_mul_single_same, one_mul, mul_one,
    Matrix.trace_single_eq_same, zero_add, add_zero, two_mul]

omit [DecidableEq I] in
theorem traceZero_commuting_squareZero_mul_square433 (N C : Mat)
    (hN : N * N = 0) (hC : C * N = N * C) : (N * C) * (N * C) = 0 := by
  calc
    (N * C) * (N * C) = N * ((C * N) * C) := by simp only [Matrix.mul_assoc]
    _ = (N * N) * (C * C) := by rw [hC]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN, zero_mul]

variable [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Tr" => Algebra.trace P k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

theorem traceZeroAlternatingScalar_eq_zero433 (i j : I) (hij : i ≠ j) (htwo : (2 : k) ≠ 0)
    (c : k) (h : ∀ X : sl, Tr (c * (X.1 * X.1).trace) = 0) : c = 0 := by
  have hmul : (2 : k) * c = 0 := by
    apply traceZeroPrimeTrace_mul_separates433 p
    intro a
    let X : sl := ⟨Matrix.single i j 1 + Matrix.single j i a, by
      change (Matrix.single i j 1 + Matrix.single j i a : Mat).trace = 0
      rw [Matrix.trace_add, Matrix.trace_single_eq_of_ne i j 1 hij,
        Matrix.trace_single_eq_of_ne j i a hij.symm, zero_add]⟩
    have hz := h X
    change Tr (c * ((Matrix.single i j 1 + Matrix.single j i a : Mat) *
      (Matrix.single i j 1 + Matrix.single j i a)).trace) = 0 at hz
    rw [traceZero_offDiagonalPairSquare_trace433 i j hij a, ← mul_assoc, mul_comm c 2] at hz
    exact hz
  exact (mul_eq_zero.mp hmul).resolve_left htwo

def traceZeroBracketAndTrace433 (A : Mat) (c : k) (X Y : sl) : P :=
  Tr ((B[X.1, Y.1] * A).trace) + Tr (c * (X.1 * Y.1).trace)

omit [Fintype k] in
theorem traceZeroBracketAndTrace_alternating433 (A : Mat) (c : k)
    (h : (2 : k) = 0 ∨ c = 0) (X : sl) : traceZeroBracketAndTrace433 p A c X X = 0 := by
  unfold traceZeroBracketAndTrace433
  rw [sub_self, Matrix.zero_mul, Matrix.trace_zero, map_zero, zero_add]
  rcases h with h₂ | hc
  · rw [traceZero_square_trace433 h₂, (show X.1.trace = 0 from X.2),
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, map_zero]
  · rw [hc, zero_mul, map_zero]

omit [Fintype k] in
theorem traceZeroBracketAndTrace_vanishes433 (A : Mat) (c : k)
    (h : (2 : k) = 0 ∨ c = 0) (N C : sl) (hN : N.1 * N.1 = 0)
    (hC : C.1 * N.1 = N.1 * C.1) : traceZeroBracketAndTrace433 p A c N C = 0 := by
  unfold traceZeroBracketAndTrace433
  rw [hC, sub_self, Matrix.zero_mul, Matrix.trace_zero, map_zero, zero_add]
  rcases h with h₂ | hc
  · have hz := traceZero_square_trace433 h₂ (N.1 * C.1)
    rw [traceZero_commuting_squareZero_mul_square433 _ _ hN hC, Matrix.trace_zero] at hz
    have htr : (N.1 * C.1).trace = 0 := sq_eq_zero_iff.mp hz.symm
    rw [htr, mul_zero, map_zero]
  · rw [hc, zero_mul, map_zero]

#print axioms traceZero_offDiagonalPairSquare_trace433
#print axioms traceZero_commuting_squareZero_mul_square433
#print axioms traceZeroAlternatingScalar_eq_zero433
#print axioms traceZeroBracketAndTrace_alternating433
#print axioms traceZeroBracketAndTrace_vanishes433

end LiftingAudit
