module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section


/-! A nontrivial valuation subring containing a Dedekind ring agrees
with the adic valuation subring of its nonzero center. -/

noncomputable section

namespace LiftingAudit

open IsDedekindDomain IsLocalRing

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L]
  [Algebra B L] [IsFractionRing B L]
  (w : ValuationSubring L) (hw : ∀ x : B, algebraMap B L x ∈ w)

private def valuationCenterInclusion : B →+* w :=
  (algebraMap B L).codRestrict w.toSubring hw

def valuationCenterIdeal : Ideal B :=
  (maximalIdeal w).comap (valuationCenterInclusion w hw)

instance : (valuationCenterIdeal w hw).IsPrime := Ideal.IsPrime.comap _

omit [IsDedekindDomain B] [IsFractionRing B L] in
theorem mem_valuationCenterIdeal_iff (x : B) :
    x ∈ valuationCenterIdeal w hw ↔ w.valuation (algebraMap B L x) < 1 := by
  exact w.valuation_lt_one_iff (valuationCenterInclusion w hw x)

omit [IsDedekindDomain B] [IsFractionRing B L] in
private theorem inv_mem_of_not_mem_valuationCenter (s : B) (hs : s ∉ valuationCenterIdeal w hw) :
    (algebraMap B L s)⁻¹ ∈ w := by
  have hunit : IsUnit (valuationCenterInclusion w hw s) :=
    not_not.mp (fun h => hs ((mem_maximalIdeal _).mpr h))
  have hv : w.valuation (algebraMap B L s) = 1 := w.valuation_eq_one_iff _ |>.mp hunit
  apply w.mem_of_valuation_le_one
  rw [map_inv₀, hv, inv_one]

theorem valuationCenterIdeal_ne_bot (hnt : w ≠ ⊤) : valuationCenterIdeal w hw ≠ ⊥ := by
  intro hbot
  apply hnt
  apply top_unique
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hnot : b ∉ valuationCenterIdeal w hw := by
    rw [hbot, Ideal.mem_bot]
    exact nonZeroDivisors.ne_zero hb
  rw [div_eq_mul_inv]
  exact mul_mem (hw a) (inv_mem_of_not_mem_valuationCenter w hw b hnot)

def valuationCenterPlace (hnt : w ≠ ⊤) : HeightOneSpectrum B :=
  ⟨valuationCenterIdeal w hw, inferInstance, valuationCenterIdeal_ne_bot w hw hnt⟩

theorem valuationCenterPlace_valuationSubring (hnt : w ≠ ⊤) :
    ((valuationCenterPlace w hw hnt).valuation L).valuationSubring = w := by
  let v := valuationCenterPlace w hw hnt
  rw [← v.valuationSubringAtPrime_eq_valuationSubring]
  apply ValuationSubring.eq_of_le_of_ne_top _ _ hnt
  rintro x ⟨a, s, hs, rfl⟩
  exact mul_mem (hw a) (inv_mem_of_not_mem_valuationCenter w hw s hs)

#print axioms valuationCenterIdeal_ne_bot
#print axioms valuationCenterPlace_valuationSubring

end LiftingAudit
