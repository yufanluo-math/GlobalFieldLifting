module

public import FiniteFieldFrobeniusEndBasis433

@[expose] public section


/-! The exponent bound used by the odd semilinear word test, expressed
in the degree of the same finite-field extension as the Frobenius basis. -/

noncomputable section

namespace LiftingAudit

set_option Elab.async false

theorem finiteFieldOddFrobeniusDegree433 (F k : Type*)
    [Field F] [Fintype F] [Field k] [Fintype k] [Algebra F k]
    (hF : 3 ≤ Fintype.card F) (s : Fin (Module.finrank F k)) (hs : 0 < s.val) :
    3 ≤ Fintype.card F ^ s.val ∧
      2 * Fintype.card F ^ s.val + 3 ≤ Fintype.card k := by
  let p := Fintype.card F
  let m := p ^ s.val
  change 3 ≤ p at hF
  have hm : 3 ≤ m := le_trans hF (Nat.le_pow hs)
  have hms : p * m ≤ p ^ Module.finrank F k := by
    change p * p ^ s.val ≤ p ^ Module.finrank F k
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) s.isLt
  have hbound : 3 * m ≤ p * m := Nat.mul_le_mul_right m hF
  have hk : Fintype.card k = p ^ Module.finrank F k := Module.card_eq_pow_finrank
  change 3 ≤ m ∧ 2 * m + 3 ≤ Fintype.card k
  exact ⟨hm, by rw [hk]; omega⟩

#print axioms finiteFieldOddFrobeniusDegree433

end LiftingAudit
