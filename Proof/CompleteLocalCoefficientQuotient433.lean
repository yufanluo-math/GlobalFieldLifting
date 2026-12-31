module

public import FiniteCoefficientAdicComplete433
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing

universe u

/-- A proper ideal quotient of the original complete Noetherian local
coefficient ring is itself complete at its own maximal ideal. -/
theorem completeLocalCoefficient_quotient433 {B : Type u}
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [IsAdicComplete (maximalIdeal B) B] (J : Ideal B) (hJ : J ≠ ⊤) :
    IsNoetherianRing (B ⧸ J) ∧ ∃ hQ : IsLocalRing (B ⧸ J), letI := hQ;
      IsAdicComplete (maximalIdeal (B ⧸ J)) (B ⧸ J) := by
  let Q := B ⧸ J
  let q := Ideal.Quotient.mk J
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hJ
  let hQ : IsLocalRing Q := IsLocalRing.of_surjective' q hs
  let : IsLocalRing Q := hQ
  let : Module.Finite B Q := Module.Finite.of_surjective (Ideal.Quotient.mkₐ B J).toLinearMap hs
  have hc := finite_algebra_adicComplete_mapped_ideal433 (S := Q) (maximalIdeal B)
  change IsAdicComplete ((maximalIdeal B).map q) Q at hc
  rw [IsLocalRing.map_maximalIdeal_of_surjective q hs] at hc
  exact ⟨isNoetherianRing_of_surjective B Q q hs, hQ, hc⟩

#print axioms completeLocalCoefficient_quotient433

end LiftingCharZero.PadicFixedDeterminant
