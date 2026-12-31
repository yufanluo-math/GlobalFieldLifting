module

public import PrincipalAdicMatrixKernel

@[expose] public section


/-! The two depth identities used in the manuscript's buffered
correction, both at the scalar and matrix level. -/

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] (π : R) (a b : ℕ)

theorem principalAdicShift_comp_last (x : PrincipalAdicQuotient π 1) :
    principalAdicShift π a (b + 1) (principalAdicShift π b 1 x) = principalAdicShift π (a + b) 1 x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [principalAdicShift_mk, pow_add, mul_assoc]
  rfl

theorem principalAdicShift_reduce_one (x : PrincipalAdicQuotient π (b + 1)) :
    principalAdicReduce π (Nat.le_succ (a + b)) (principalAdicShift π a (b + 1) x) =
      principalAdicShift π a b (principalAdicReduce π (Nat.le_succ b) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change principalAdicReduce π (Nat.le_succ (a + b))
    (principalAdicShift π a (b + 1) (principalAdicMk π (b + 1) x)) =
      principalAdicShift π a b (principalAdicMk π b x)
  simp only [principalAdicShift_mk]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ha : b + 1 ≤ a)

/-- The last coefficient layer at depth `b` inside the wide correction
window, multiplied by the window depth `a`, is exactly the last layer at
depth `a+b` in the original target. -/
theorem principalMatrixExp_comp_last (X : Matrix ι ι (PrincipalAdicQuotient π 1)) :
    principalMatrixExp π a (b + 1) ha (Multiplicative.ofAdd (principalMatrixShift π b 1 X)) =
      principalMatrixExp π (a + b) 1 (by omega) (Multiplicative.ofAdd X) := by
  apply Units.ext
  change 1 + principalMatrixShift π a (b + 1) (principalMatrixShift π b 1 X) =
    1 + principalMatrixShift π (a + b) 1 X
  exact congrArg ((1 : Matrix ι ι (PrincipalAdicQuotient π (a + b + 1))) + ·)
    (Matrix.ext fun i j => principalAdicShift_comp_last π a b (X i j))

/-- Multiplying a wide correction into a section commutes with reduction
from height `a+b+1` to height `a+b`. -/
theorem principalMatrixExp_reduce_one (X : Matrix ι ι (PrincipalAdicQuotient π (b + 1))) :
    GeneralLinearGroup.map (principalAdicReduce π (Nat.le_succ (a + b)))
      (principalMatrixExp π a (b + 1) ha (Multiplicative.ofAdd X)) =
        principalMatrixExp π a b (by omega)
          (Multiplicative.ofAdd ((principalAdicReduce π (Nat.le_succ b)).mapMatrix X)) := by
  apply Units.ext
  change (principalAdicReduce π (Nat.le_succ (a + b))).mapMatrix
      (1 + principalMatrixShift π a (b + 1) X) =
    1 + principalMatrixShift π a b ((principalAdicReduce π (Nat.le_succ b)).mapMatrix X)
  rw [map_add, map_one]
  exact congrArg ((1 : Matrix ι ι (PrincipalAdicQuotient π (a + b))) + ·)
    (Matrix.ext fun i j => principalAdicShift_reduce_one π a b (X i j))

#print axioms principalMatrixExp_comp_last
#print axioms principalMatrixExp_reduce_one

end LiftingAudit
