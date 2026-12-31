module

public import TraceZeroScalarBracketCentralizer433

@[expose] public section


/-! The odd-characteristic polarization step for the cross term of an
alternating form uses the actual trace-zero space and scalar quotient. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

theorem traceZeroScalarQuotientBracket_add_left433 (X Y : Mat) (qA : Q) :
    traceZeroScalarQuotientBracket (X + Y) qA =
      traceZeroScalarQuotientBracket X qA + traceZeroScalarQuotientBracket Y qA := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) qA
  change (Submodule.Quotient.mk ((X + Y) * A - A * (X + Y)) : Q) =
    Submodule.Quotient.mk (X * A - A * X) + Submodule.Quotient.mk (Y * A - A * Y)
  rw [add_mul, mul_add, add_sub_add_comm]
  rfl

theorem traceZeroOddCrossBracket_eq_zero433 [Nonempty I] (htwo : (2 : k) ≠ 0)
    (hrank : 3 ≤ Fintype.card I ∨ (Fintype.card I : k) ≠ 0)
    (f : sl →+ Q)
    (hsym : ∀ X Y : sl, traceZeroScalarQuotientBracket (Y : Mat) (f X) =
      traceZeroScalarQuotientBracket (X : Mat) (f Y))
    (hdiag : ∀ X : sl, traceZeroScalarQuotientBracket (X : Mat) (f X) = 0) :
    f = 0 := by
  have hcross (X Y : sl) : traceZeroScalarQuotientBracket (Y : Mat) (f X) = 0 := by
    have h := hdiag (X + Y)
    simp only [Submodule.coe_add, f.map_add, traceZeroScalarQuotientBracket_add_left433,
      map_add, hdiag X, hdiag Y, zero_add, add_zero, ← hsym X Y] at h
    have hsmul : (2 : k) • traceZeroScalarQuotientBracket (Y : Mat) (f X) = 0 := by
      rw [two_smul]
      exact h
    exact (isUnit_iff_ne_zero.mpr htwo).smul_eq_zero.mp hsmul
  ext X
  exact traceZeroScalarQuotient_fixed_eq_zero433 hrank (f X) fun Y hY =>
    hcross X ⟨Y, hY⟩

#print axioms traceZeroScalarQuotientBracket_add_left433
#print axioms traceZeroOddCrossBracket_eq_zero433

end LiftingAudit
