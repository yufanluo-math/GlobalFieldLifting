module

public import AdicResidueMinpoly
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing Polynomial

namespace LiftingAudit.AdicResidueAlgebraicClosure

open CompletionCutoutResidue SpectralAdicProlongation AdicResidueMinpoly

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K
local notation "k" => ResidueField O
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "κ" => ResidueField w

local instance : Algebra k κ :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

/-- The residue field of the actual spectral prolongation is algebraically
    closed when the residue field of the completion is finite. -/
theorem residue_isAlgClosed [Finite (ResidueField (v.adicCompletionIntegers K))] :
    IsAlgClosed κ := by
  let : Algebra.IsAlgebraic k κ := isAlgebraic_residue K v
  let : PerfectField κ := Algebra.IsAlgebraic.perfectField (K := k)
  have hint : (closureValuation K v).Integers w :=
    Valuation.valuationSubring.integers _
  let : IsIntegrallyClosed w := hint.isIntegrallyClosed
  let : IsFractionRing w Ω := hint.isFractionRing
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  let r := residue w
  let i := algebraMap w Ω
  have hpl : p ∈ lifts r :=
    (lifts_iff_coeff_lifts (f := r) p).mpr fun n => residue_surjective (p.coeff n)
  obtain ⟨q, hq, _, hqm⟩ := lifts_and_degree_eq_and_monic hpl hp
  have hqi : Irreducible q :=
    Monic.irreducible_of_irreducible_map r q hqm (hq.symm ▸ hirr)
  have hqL : Irreducible (q.map i) :=
    (hqm.irreducible_iff_irreducible_map_fraction_map (K := Ω)).mp hqi
  have hderiv : (q.map i).derivative ≠ 0 := by
    intro hz
    rw [derivative_map] at hz
    have hz' : q.derivative = 0 := by
      apply Polynomial.map_injective i (IsFractionRing.injective _ _)
      rw [Polynomial.map_zero]
      exact hz
    have hp0 := (separable_iff_derivative_ne_zero hirr).mp (PerfectField.separable_of_irreducible hirr)
    apply hp0
    rw [← hq, derivative_map, hz', Polynomial.map_zero]
  have hsep : (q.map i).Separable := (separable_iff_derivative_ne_zero hqL).mpr hderiv
  have hdeg : (q.map i).degree ≠ 0 := (degree_pos_of_irreducible hqL).ne'
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (q.map i) hdeg hsep
  have hxroot : aeval x q = 0 := by
    rw [aeval_def, ← eval_map]
    exact hx
  have hxin : x ∈ w := hint.mem_of_integral ⟨q, hqm, hxroot⟩
  let z : w := ⟨x, hxin⟩
  have hqz : q.eval z = 0 := by
    apply (IsFractionRing.injective w Ω)
    rw [map_zero, ← eval₂_at_apply]
    exact hxroot
  refine ⟨r z, ?_⟩
  rw [← hq, eval_map, eval₂_at_apply, hqz, map_zero]

/-- Identification over the actual base residue field. -/
def residueAlgClosureEquiv [Finite (ResidueField (v.adicCompletionIntegers K))] :
    κ ≃ₐ[k] AlgebraicClosure k := by
  let : IsAlgClosure k κ := ⟨residue_isAlgClosed K v, isAlgebraic_residue K v⟩
  exact IsAlgClosure.equiv k κ (AlgebraicClosure k)

#print axioms residue_isAlgClosed
#print axioms residueAlgClosureEquiv

end LiftingAudit.AdicResidueAlgebraicClosure
