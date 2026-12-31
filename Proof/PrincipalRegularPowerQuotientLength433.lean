module

public import PrincipalRegularPowerLength433
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-! Change the base ring back from an intermediate ideal quotient after
applying the length formula for a principal regular power. -/

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable {R : Type*} [CommRing R]

private theorem length_quotient_sup_eq433 (J I : Ideal R) :
    Module.length R (R ⧸ (J ⊔ I)) =
      Module.length (R ⧸ J) ((R ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) := by
  let e : ((R ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) ≃ₐ[R] (R ⧸ (J ⊔ I)) :=
    DoubleQuot.quotQuotEquivQuotSupₐ R J I
  have hq : Function.Surjective (algebraMap R (R ⧸ J)) := Ideal.Quotient.mk_surjective
  exact e.toLinearEquiv.length_eq.symm.trans (Module.length_eq_of_surjective hq)

private theorem length_quotient_sup_span_eq433 (J : Ideal R) (z : R) :
    Module.length R (R ⧸ (J ⊔ Ideal.span ({z} : Set R))) =
      Module.length (R ⧸ J)
        ((R ⧸ J) ⧸ Ideal.span ({Ideal.Quotient.mk J z} : Set (R ⧸ J))) := by
  rw [length_quotient_sup_eq433, Ideal.map_span, Set.image_singleton]

/-- A nonzerodivisor in `R/J` multiplies quotient length by its exponent,
with all lengths measured over the original ring `R`. -/
theorem length_quotient_sup_principal_pow433 (J : Ideal R) (z : R)
    (hz : Ideal.Quotient.mk J z ∈ nonZeroDivisors (R ⧸ J)) (n : ℕ) :
    Module.length R (R ⧸ (J ⊔ Ideal.span ({z ^ n} : Set R))) =
      (n : ℕ∞) * Module.length R (R ⧸ (J ⊔ Ideal.span ({z} : Set R))) := by
  rw [length_quotient_sup_span_eq433 J (z ^ n), length_quotient_sup_span_eq433 J z, map_pow]
  exact length_quotient_principal_pow433 (Ideal.Quotient.mk J z) hz n

/-- The same length formula with regularity expressed as injective scalar
multiplication by the original element on the intermediate quotient. -/
theorem length_quotient_sup_principal_pow_of_regular433 (J : Ideal R) (z : R)
    (hz : IsSMulRegular (R ⧸ J) z) (n : ℕ) :
    Module.length R (R ⧸ (J ⊔ Ideal.span ({z ^ n} : Set R))) =
      (n : ℕ∞) * Module.length R (R ⧸ (J ⊔ Ideal.span ({z} : Set R))) := by
  apply length_quotient_sup_principal_pow433 J z _ n
  apply mem_nonZeroDivisors_iff_left.mpr
  intro a ha
  apply hz
  change Ideal.Quotient.mk J z * a = Ideal.Quotient.mk J z * 0
  rw [ha, mul_zero]

#print axioms length_quotient_sup_principal_pow433
#print axioms length_quotient_sup_principal_pow_of_regular433

end LiftingCharZero.PadicFixedDeterminant
