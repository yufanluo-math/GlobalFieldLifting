module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.FieldTheory.Perfect

@[expose] public section


/-! Identify both fraction fields in the lifting statement with the
localizations obtained by inverting p. -/
noncomputable section
namespace LiftingAudit.NumberField.SelmerOriginalPrime
open IsLocalRing
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3700
variable {R : Type} [CommRing R]

open scoped nonZeroDivisors

theorem mainNumberFiveSecondInvert433 [IsDomain R] [IsDiscreteValuationRing R]
    {a : R} (ha : a ≠ 0) (mem : a ∈ maximalIdeal R) :
    IsLocalization.Away a (FractionRing R) := by
  have cofinal : ∀ x ∈ R⁰, ∃ y ∈ Submonoid.powers a, x ∣ y := by
    intro x hx
    have ne : Ideal.span {x} ≠ (⊥ : Ideal R) :=
      mt Ideal.span_singleton_eq_bot.mp (nonZeroDivisors.ne_zero hx)
    obtain ⟨n,eq⟩ := exists_maximalIdeal_pow_eq_of_principal R
      (IsPrincipalIdealRing.principal _) (Ideal.span {x}) ne
    refine ⟨a ^ n, ⟨n,rfl⟩, ?_⟩
    rw [← Ideal.mem_span_singleton, eq]
    exact Ideal.pow_mem_pow mem n
  exact (IsLocalization.iff_of_le_of_exists_dvd _ R⁰
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha) cofinal).mpr inferInstance

#print axioms mainNumberFiveSecondInvert433
#check mainNumberFiveSecondInvert433

theorem mainNumberFiveSecondInvertBase433 (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] [CharP k p] :
    IsLocalization.Away (p : WittVector p k) (FractionRing (WittVector p k)) := by
  have irr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  exact mainNumberFiveSecondInvert433 irr.ne_zero
    (by rw [irr.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self _)

#print axioms mainNumberFiveSecondInvertBase433
#check mainNumberFiveSecondInvertBase433

theorem mainNumberFiveSecondInvertLift433 (p : ℕ) [hp : Fact p.Prime]
    {k : Type} [Field k] [CharP k p]
    [IsDomain R] [IsDiscreteValuationRing R] [CharZero R] (i : k →+* ResidueField R) :
    IsLocalization.Away (p : R) (FractionRing R) := by
  apply mainNumberFiveSecondInvert433 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ← map_natCast i, CharP.cast_eq_zero k p,
    map_zero]

#print axioms mainNumberFiveSecondInvertLift433
#check mainNumberFiveSecondInvertLift433
end LiftingAudit.NumberField.SelmerOriginalPrime
end
