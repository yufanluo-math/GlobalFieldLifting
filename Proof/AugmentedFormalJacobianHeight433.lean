module

public import DummyVariableMinor433
public import RegularPresentationDimension433
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries RingTheory.Sequence

set_option maxHeartbeats 1800000

/-- The presentation obtained from a prime regular-sequence presentation by
adjoining an independent variable has the correct localized ideal height.
The fraction field of its prime quotient is a regular local ring. These are
the ring-theoretic generic-point hypotheses for the formal Jacobian criterion. -/
theorem augmented_formal_jacobian_generic_hypotheses
    {k σ : Type*} [Field k] [Finite σ] {r : ℕ} (F : Fin r → MvPowerSeries σ k)
    [(Ideal.span (Set.range F)).IsPrime]
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn F)) :
    let A := MvPowerSeries (Option σ) k
    let P := (Ideal.span (Set.range F)).map unchangedFormalEquation433
    ∃ hP : P.IsPrime,
      letI : P.IsPrime := hP
      IsRegularLocalRing (FractionRing (A ⧸ P)) ∧
      (P.map (algebraMap A (Localization.AtPrime P))).height = r := by
  classical
  let B := MvPowerSeries σ k
  let A := MvPowerSeries (Option σ) k
  let I : Ideal B := Ideal.span (Set.range F)
  let E := (MvPowerSeries.optionEquivLeft σ k).symm.toRingEquiv
  let P₀ : Ideal (PowerSeries B) := I.map PowerSeries.C
  let P : Ideal A := I.map unchangedFormalEquation433
  have hP₀ : P₀.IsPrime := (prime_fibre_after_adjoining_formal_variable F).1
  let : P₀.IsPrime := hP₀
  have hmap : P₀.map E = P := by
    change (I.map PowerSeries.C).map E = I.map (E.toRingHom.comp PowerSeries.C)
    exact Ideal.map_map PowerSeries.C E.toRingHom
  have hP : P.IsPrime := hmap ▸ (Ideal.map_isPrime_of_equiv E : (P₀.map E).IsPrime)
  let : P.IsPrime := hP
  have hspan : Ideal.ofList (List.ofFn F) = I := by
    change Ideal.span {g : B | g ∈ List.ofFn F} = Ideal.span (Set.range F)
    exact congrArg Ideal.span (Set.ext (fun g => List.mem_ofFn' F g))
  have hex : IsRegular (PowerSeries B) ((List.ofFn F).map PowerSeries.C) :=
    regular_sequence_after_adjoining_formal_variable (List.ofFn F) hreg
  have hgen : Ideal.ofList ((List.ofFn F).map PowerSeries.C) = P₀ := by
    rw [← Ideal.map_ofList, hspan]
  have hh := height_of_prime_generated_by_regular_list P₀ _ hex.1 hgen
  rw [List.length_map, List.length_ofFn] at hh
  have hPht : P.height = r := by
    rw [← hmap, RingEquiv.height_map, hh]
  have hdisj : Disjoint (P.primeCompl : Set A) (P : Set A) := Set.disjoint_left.mpr
    fun x hx hy => hx hy
  exact ⟨hP, inferInstance, (IsLocalization.height_map_of_disjoint P.primeCompl P hdisj).trans hPht⟩

#print axioms augmented_formal_jacobian_generic_hypotheses

end LiftingCharZero.PadicFixedDeterminant
