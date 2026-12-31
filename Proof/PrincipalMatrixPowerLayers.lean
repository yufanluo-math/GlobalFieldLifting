module

public import PrincipalAdicMatrixKernel

@[expose] public section


/-! Raising a matrix near the identity to the p-th power takes the
actual p^m layer to the p^(m+1) layer with the same mod-p matrix. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (p m : ℕ)

local notation "w" => (p : R)
local notation "B" => PrincipalAdicQuotient w 2
local notation "C" => PrincipalAdicQuotient w (m + 2)
local notation "r" => principalAdicReduce w (show 1 ≤ 2 by omega)

theorem principalMatrixShift_nsmul_eq_next (X : Matrix ι ι B) :
    p • principalMatrixShift w m 2 X = principalMatrixShift w (m + 1) 1 ((r).mapMatrix X) := by
  apply Matrix.ext
  intro i j
  change p • principalAdicShift w m 2 (X i j) =
    principalAdicShift w (m + 1) 1 (r (X i j))
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X i j)
  rw [← hx]
  change p • principalAdicShift w m 2 (principalAdicMk w 2 x) =
    principalAdicShift w (m + 1) 1 (principalAdicMk w 1 x)
  rw [principalAdicShift_mk, principalAdicShift_mk, ← map_nsmul]
  congr 1
  simp [nsmul_eq_mul, pow_succ, mul_assoc, mul_left_comm]

theorem principalMatrixExp_pow_eq_next (h : 2 ≤ m) (X : Matrix ι ι B) :
    (principalMatrixExp w m 2 h (Multiplicative.ofAdd X)) ^ p =
      principalMatrixExp w (m + 1) 1 (by omega) (Multiplicative.ofAdd ((r).mapMatrix X)) := by
  rw [← map_pow]
  apply Units.ext
  change 1 + principalMatrixShift w m 2 (p • X) =
    1 + principalMatrixShift w (m + 1) 1 ((r).mapMatrix X)
  congr 1
  calc
    principalMatrixShift w m 2 (p • X) = p • principalMatrixShift w m 2 X := by
      apply Matrix.ext
      intro i j
      change principalAdicShift w m 2 (p • X i j) =
        p • principalAdicShift w m 2 (X i j)
      exact map_nsmul (principalAdicShift w m 2) _ _
    _ = _ := principalMatrixShift_nsmul_eq_next p m X

theorem principalMatrixExp_reduce_to_first (h : 2 ≤ m) (X : Matrix ι ι B) :
    GeneralLinearGroup.map (principalAdicReduce w (show m + 1 ≤ m + 2 by omega))
      (principalMatrixExp w m 2 h (Multiplicative.ofAdd X)) =
      principalMatrixExp w m 1 (by omega) (Multiplicative.ofAdd ((r).mapMatrix X)) := by
  apply Units.ext
  let t := principalAdicReduce w (show m + 1 ≤ m + 2 by omega)
  change t.mapMatrix (1 + principalMatrixShift w m 2 X) =
    1 + principalMatrixShift w m 1 ((r).mapMatrix X)
  rw [map_add, map_one]
  congr 1
  apply Matrix.ext
  intro i j
  change t (principalAdicShift w m 2 (X i j)) = principalAdicShift w m 1 (r (X i j))
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (X i j)
  rw [← hx]
  change t (principalAdicShift w m 2 (principalAdicMk w 2 x)) =
    principalAdicShift w m 1 (principalAdicMk w 1 x)
  rw [principalAdicShift_mk, principalAdicShift_mk]
  rfl

#print axioms principalMatrixShift_nsmul_eq_next
#print axioms principalMatrixExp_pow_eq_next
#print axioms principalMatrixExp_reduce_to_first

end LiftingAudit
