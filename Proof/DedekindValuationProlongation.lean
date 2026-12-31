module

public import DedekindValuationCenter
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section


/-! Restricting an actual prolongation to a finite field stage gives an
adic valuation at a prime above the given base prime. This formulation
also applies to a chosen integral-closure model of the finite stage. -/

noncomputable section

namespace LiftingAudit

open IsDedekindDomain

variable {A K B L : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K] [CommRing B] [IsDedekindDomain B]
  [Field L] [Algebra K L] [Algebra A B] [Algebra.IsIntegral A B]
  [Algebra A L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower A K L] [IsScalarTower A B L]

theorem exists_place_above_of_valuationProlongation (v : HeightOneSpectrum A)
    (w : ValuationSubring L)
    (hw : w.comap (algebraMap K L) = (v.valuation K).valuationSubring) :
    ∃ q : HeightOneSpectrum B, q.under A = v ∧ (q.valuation L).valuationSubring = w := by
  have hbase (a : A) : algebraMap A L a ∈ w := by
    have ha : algebraMap A K a ∈ (v.valuation K).valuationSubring := v.valuation_le_one a
    rw [← hw] at ha
    rw [IsScalarTower.algebraMap_apply A K L]
    exact ha
  have hB (b : B) : algebraMap B L b ∈ w := by
    let f := (algebraMap A L).codRestrict w.toSubring hbase
    let : Algebra A w := f.toAlgebra
    let : IsScalarTower A w L := IsScalarTower.of_algebraMap_eq' rfl
    have hInt : IsIntegral A (algebraMap B L b) :=
      (Algebra.IsIntegral.isIntegral b).map (IsScalarTower.toAlgHom A B L)
    have hRing : w.valuation.Integers w :=
      ⟨Subtype.val_injective, w.valuation_le_one, fun {_} h =>
        ⟨⟨_, w.mem_of_valuation_le_one _ h⟩, rfl⟩⟩
    exact w.mem_of_valuation_le_one _ (hRing.mem_of_integral (hInt.tower_top (A := w)))
  have hnt : w ≠ ⊤ := by
    intro h
    have htop : (v.valuation K).valuationSubring = ⊤ := by
      rw [← hw, h]
      ext x
      simp
    rw [Valuation.valuationSubring_eq_top_iff] at htop
    exact htop inferInstance
  let q := valuationCenterPlace w hB hnt
  refine ⟨q, ?_, valuationCenterPlace_valuationSubring w hB hnt⟩
  apply HeightOneSpectrum.ext
  ext a
  change algebraMap A B a ∈ valuationCenterIdeal w hB ↔ a ∈ v.asIdeal
  rw [mem_valuationCenterIdeal_iff, ← IsScalarTower.algebraMap_apply A B L,
    IsScalarTower.algebraMap_apply A K L, ← v.valuation_lt_one_iff_mem (K := K)]
  have hvalu : (w.valuation.comap (algebraMap K L)).IsEquiv (v.valuation K) := by
    apply (Valuation.isEquiv_iff_valuationSubring _ _).2
    calc
      (w.valuation.comap (algebraMap K L)).valuationSubring = w.comap (algebraMap K L) := by
        ext x
        exact w.valuation_le_one_iff _
      _ = _ := hw
  exact Valuation.isEquiv_iff_val_lt_one.mp hvalu

#print axioms exists_place_above_of_valuationProlongation

end LiftingAudit
