module

public import TruncatedJordanFrobeniusMatrix

@[expose] public section


noncomputable section
set_option maxHeartbeats 2000000

namespace LiftingCharZero.TameJordan

open Matrix

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- In the actual monomial frame, multiplication by `t` is the
one-position truncated Jordan shift. -/
theorem truncatedRootMatrix_apply (n : ℕ) (i j : Fin n) :
    Algebra.leftMulMatrix (truncatedMonomialBasis R n) (truncatedRoot R n) i j =
      if i.val = j.val + 1 then 1 else 0 := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, truncatedMonomialBasis_apply, ← pow_succ']
  by_cases h : j.val + 1 < n
  · let l : Fin n := ⟨j.val + 1, h⟩
    change (truncatedMonomialBasis R n).repr (truncatedRoot R n ^ l.val) i = _
    rw [← truncatedMonomialBasis_apply R n l, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hi : l = i
    · have hv : i.val = j.val + 1 := congrArg Fin.val hi.symm
      simp [hi, hv]
    · have hv : i.val ≠ j.val + 1 := fun hh => hi (Fin.ext hh.symm)
      simp [hi, hv]
  · have hj : j.val + 1 = n := by omega
    have hi : i.val ≠ j.val + 1 := fun e => i.isLt.ne (e.trans hj)
    rw [if_neg hi, hj, truncatedRoot_pow, map_zero, Finsupp.zero_apply]

/-- In the same frame the actual multiplication by `1+t` is the
identity plus the literal Jordan shift. -/
theorem truncatedUnipotentMatrix_apply (n : ℕ) (i j : Fin n) :
    truncatedUnipotentMatrix R n i j = (1 : Matrix (Fin n) (Fin n) R) i j +
      (if i.val = j.val + 1 then 1 else 0) := by
  rw [truncatedUnipotentMatrix, map_add, map_one, Matrix.add_apply, truncatedRootMatrix_apply]

#print axioms truncatedRootMatrix_apply
#print axioms truncatedUnipotentMatrix_apply

end LiftingCharZero.TameJordan
