module

public import Mathlib.RingTheory.AdicCompletion.Algebra

@[expose] public section


/-! Multiplication by the indicated power identifies the exact coefficient
module with a principal ideal layer in a higher adic quotient. -/

noncomputable section

namespace LiftingAudit

variable {R : Type*} [CommRing R] (π : R)

abbrev principalAdicIdeal : Ideal R := Ideal.span ({π} : Set R)

abbrev PrincipalAdicQuotient (n : ℕ) := R ⧸ (principalAdicIdeal π) ^ n

abbrev principalAdicMk (n : ℕ) : R →+* PrincipalAdicQuotient π n := Ideal.Quotient.mk _

abbrev principalAdicReduce {m n : ℕ} (h : m ≤ n) :
    PrincipalAdicQuotient π n →+* PrincipalAdicQuotient π m :=
  Ideal.Quotient.factorPow (principalAdicIdeal π) h

theorem principalAdic_mem_pow_iff {m : ℕ} {x : R} :
    x ∈ (principalAdicIdeal π) ^ m ↔ π ^ m ∣ x := by
  rw [principalAdicIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

/-- An element of `R/(π^t)` multiplied by `π^m` inside `R/(π^(m+t))`. -/
def principalAdicShift (m t : ℕ) : PrincipalAdicQuotient π t →ₗ[R] PrincipalAdicQuotient π (m + t) :=
  ((principalAdicIdeal π) ^ t).liftQ
    (π ^ m • (((principalAdicIdeal π) ^ (m + t)).mkQ)) (by
    intro x hx
    change π ^ m • (((principalAdicIdeal π) ^ (m + t)).mkQ x) = 0
    rw [← map_smul]
    change principalAdicMk π (m + t) (π ^ m * x) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_add]
    exact Ideal.mul_mem_mul ((principalAdic_mem_pow_iff π).mpr (dvd_refl _)) hx)

@[simp]
theorem principalAdicShift_mk (m t : ℕ) (x : R) :
    principalAdicShift π m t (principalAdicMk π t x) = principalAdicMk π (m + t) (π ^ m * x) := by
  change (π ^ m : R) • ((((principalAdicIdeal π) ^ (m + t)).mkQ) x) = _
  rw [← map_smul]
  rfl

theorem principalAdicShift_reduce (m t : ℕ) (x : PrincipalAdicQuotient π t) :
    principalAdicReduce π (show m ≤ m + t by omega) (principalAdicShift π m t x) = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [principalAdicShift_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((principalAdic_mem_pow_iff π).mpr (dvd_mul_right _ _))

theorem principalAdicShift_range (m t : ℕ) (x : PrincipalAdicQuotient π (m + t)) :
    x ∈ Set.range (principalAdicShift π m t) ↔
      principalAdicReduce π (show m ≤ m + t by omega) x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact principalAdicShift_reduce π m t y
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    intro hx
    change principalAdicMk π m x = 0 at hx
    obtain ⟨y, hy⟩ := (principalAdic_mem_pow_iff π).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    exact ⟨principalAdicMk π t y, (principalAdicShift_mk π m t y).trans (congrArg _ hy.symm)⟩

theorem principalAdicShift_injective [IsDomain R] (hπ : π ≠ 0) (m t : ℕ) :
    Function.Injective (principalAdicShift π m t) := by
  have hker (x : PrincipalAdicQuotient π t) (hx : principalAdicShift π m t x = 0) : x = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [principalAdicShift_mk] at hx
    obtain ⟨y, hy⟩ := (principalAdic_mem_pow_iff π).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    rw [pow_add, mul_assoc] at hy
    have h : x = π ^ t * y := mul_left_cancel₀ (pow_ne_zero _ hπ) hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((principalAdic_mem_pow_iff π).mpr ⟨y, h⟩)
  intro x y h
  exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, h, sub_self]))

theorem principalAdicShift_mul_zero {m t : ℕ} (h : t ≤ m)
    (x y : PrincipalAdicQuotient π t) : principalAdicShift π m t x * principalAdicShift π m t y = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [principalAdicShift_mk, principalAdicShift_mk, ← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (Ideal.pow_le_pow_right (show m + t ≤ m + m by omega))
  rw [pow_add]
  exact Ideal.mul_mem_mul ((principalAdic_mem_pow_iff π).mpr (dvd_mul_right _ _))
    ((principalAdic_mem_pow_iff π).mpr (dvd_mul_right _ _))

theorem principalAdicShift_mul (m t : ℕ) (x : PrincipalAdicQuotient π (m + t))
    (y : PrincipalAdicQuotient π t) :
    x * principalAdicShift π m t y =
      principalAdicShift π m t (principalAdicReduce π (show t ≤ m + t by omega) x * y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  change principalAdicMk π (m + t) x * principalAdicShift π m t (principalAdicMk π t y) =
    principalAdicShift π m t (principalAdicMk π t x * principalAdicMk π t y)
  rw [principalAdicShift_mk, ← map_mul, ← map_mul, principalAdicShift_mk]
  rw [mul_left_comm]

#print axioms principalAdicShift_range
#print axioms principalAdicShift_injective
#print axioms principalAdicShift_mul_zero
#print axioms principalAdicShift_mul

end LiftingAudit
