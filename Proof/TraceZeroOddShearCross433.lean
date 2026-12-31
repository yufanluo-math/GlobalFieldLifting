module

public import TraceZeroOddCrossBracket433
public import ElementaryTraceDualQuotient
public import Mathlib.FieldTheory.Finite.Trace

@[expose] public section


/-! Derive the bracket equations from the actual finite-field trace
shear equation and eliminate the odd-characteristic cross pairing. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι k
local notation "Q" => Mat ⧸ traceZeroScalarLine k ι
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap ι k k)

def traceZeroMatBracket433 (X Y : sl) : sl :=
  ⟨(X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat), by
    change Matrix.trace ((X : Mat) * (Y : Mat) - (Y : Mat) * (X : Mat)) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (X : Mat) (Y : Mat), sub_self]⟩

omit [DecidableEq ι] in
private theorem trZeroBracket_self (X : sl) : traceZeroMatBracket433 X X = 0 := by
  apply Subtype.ext
  exact sub_self _

omit [DecidableEq ι] in
private theorem trZeroBracket_rev (X Y : sl) :
    traceZeroMatBracket433 Y X = -traceZeroMatBracket433 X Y := by
  apply Subtype.ext
  exact (neg_sub _ _).symm

private theorem trace_pair_bracket_eq433 (i₀ : ι) (X Y : sl) (A : Q) :
    quotientScalarsEquivTraceDual i₀ (traceZeroScalarQuotientBracket (Y : Mat) A) X =
      quotientScalarsEquivTraceDual i₀ A (traceZeroMatBracket433 X Y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k ι) A
  change quotientScalarsEquivTraceDual i₀
    (Submodule.Quotient.mk ((Y : Mat) * a - a * (Y : Mat))) X =
      quotientScalarsEquivTraceDual i₀ (Submodule.Quotient.mk a) (traceZeroMatBracket433 X Y)
  simp only [quotientScalarsEquivTraceDual_apply, traceZeroMatBracket433, mul_sub, sub_mul,
    Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (X : Mat) a (Y : Mat)]

variable [Finite k] [Algebra (ZMod (ringChar k)) k]

local notation "Tr" => Algebra.trace (ZMod (ringChar k)) k

private theorem trace_pair_separates433 (i₀ : ι) (A B : Q)
    (h : ∀ X : sl,
      Tr (quotientScalarsEquivTraceDual i₀ A X) = Tr (quotientScalarsEquivTraceDual i₀ B X)) :
    A = B := by
  apply (quotientScalarsEquivTraceDual (R := k) i₀).injective
  apply LinearMap.ext
  intro X
  by_contra hn
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate k (sub_ne_zero.mpr hn)
  have hscaled := h (b • X)
  apply hb
  rw [mul_comm, mul_sub, map_sub]
  apply sub_eq_zero.mpr
  simpa only [map_smul, smul_eq_mul] using hscaled

theorem traceZeroOddShearCross_eq_zero433 [Nonempty ι] (i₀ : ι) (htwo : (2 : k) ≠ 0)
    (hrank : 3 ≤ Fintype.card ι ∨ (Fintype.card ι : k) ≠ 0)
    (f : sl →+ Q)
    (h : ∀ a X Y : sl,
      Tr (quotientScalarsEquivTraceDual i₀ (f X) (traceZeroMatBracket433 a Y)) =
      Tr (quotientScalarsEquivTraceDual i₀ (f Y) (traceZeroMatBracket433 a X))) :
    f = 0 := by
  refine traceZeroOddCrossBracket_eq_zero433 htwo hrank f ?_ ?_
  · intro X Y
    apply trace_pair_separates433 i₀
    intro a
    simpa only [trace_pair_bracket_eq433] using h a X Y
  · intro X
    apply trace_pair_separates433 i₀
    intro Y
    have hz := h X X Y
    rw [trZeroBracket_self, map_zero, map_zero] at hz
    rw [trace_pair_bracket_eq433, trZeroBracket_rev, map_neg, map_neg, hz, neg_zero,
      map_zero, LinearMap.zero_apply, map_zero]

#print axioms traceZeroOddShearCross_eq_zero433

end LiftingAudit
