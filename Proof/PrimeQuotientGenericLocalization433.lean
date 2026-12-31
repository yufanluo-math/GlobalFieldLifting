module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open scoped nonZeroDivisors

/-- The localization of the actual prime quotient at its generic point is
the fraction field of that quotient. In particular it is regular local. -/
theorem prime_quotient_generic_localization_regular {A : Type*} [CommRing A]
    (P : Ideal A) [P.IsPrime] :
    let B := A ⧸ P
    let Q := P.map (Ideal.Quotient.mk P)
    ∃ hQ : Q.IsPrime,
      letI : Q.IsPrime := hQ
      Nonempty (Localization.AtPrime Q ≃ₐ[B] FractionRing B) ∧
        IsRegularLocalRing (Localization.AtPrime Q) := by
  let B := A ⧸ P
  let Q : Ideal B := P.map (Ideal.Quotient.mk P)
  have hQeq : Q = ⊥ := Ideal.map_quotient_self P
  have hQ : Q.IsPrime := by
    rw [hQeq]
    infer_instance
  let : Q.IsPrime := hQ
  have hden : Q.primeCompl = nonZeroDivisors B := by
    ext x
    change x ∉ Q ↔ x ∈ nonZeroDivisors B
    simp [hQeq, mem_nonZeroDivisors_iff_ne_zero]
  let S := Localization.AtPrime Q
  have : IsFractionRing B S := by
    change IsLocalization (nonZeroDivisors B) S
    rw [← hden]
    infer_instance
  let e := IsLocalization.algEquiv (nonZeroDivisors B) S (FractionRing B)
  exact ⟨hQ, ⟨e⟩, IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv⟩

#print axioms prime_quotient_generic_localization_regular

end LiftingCharZero.PadicFixedDeterminant
