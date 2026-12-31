module

public import FormalFrobeniusBasis433
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

/-- The degree over the actual Frobenius image field is the dimension for
the Frobenius scalar action on the underlying field. -/
theorem finrank_frobenius_fieldRange433 {L : Type*} [Field L] {p : ℕ} [ExpChar L p] :
    Module.finrank (frobenius L p).fieldRange L =
      Module.finrank L (FrobeniusTarget433 L p) := by
  symm
  apply Algebra.finrank_eq_of_equiv_equiv
    (frobenius L p).rangeRestrictFieldEquiv (frobeniusTargetEquiv433 L p)
  apply RingHom.ext
  intro x
  rfl

/-- Every element has its `p`-th power in the image subfield used in the
degree calculation. -/
theorem primePower_mem_frobenius_image_algebraMap433 {L : Type*} [Field L]
    {p : ℕ} [ExpChar L p] (x : L) :
    x ^ p ∈ Set.range (algebraMap (frobenius L p).fieldRange L) :=
  ⟨(frobenius L p).rangeRestrictField x, rfl⟩

#print axioms finrank_frobenius_fieldRange433
#print axioms primePower_mem_frobenius_image_algebraMap433

end LiftingCharZero.PadicFixedDeterminant
