module

public import TransverseFormalArc433
public import Mathlib.RingTheory.WittVector.Teichmuller

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries LiftingCharZero.FormalArc

/-- Evaluation of the actual coefficient-mapped series agrees with the
original arc evaluation along the extended coefficient map. -/
theorem evalAlongArc_map_source_coefficients433
    {k l σ : Type*} [Field k] [Field l] [Finite σ]
    (i : k →+* l) (x : σ → PowerSeries l) (hx : ∀ j, PowerSeries.constantCoeff (x j) = 0)
    (f : MvPowerSeries σ k) :
    evalAlongArc (RingHom.id l) x (MvPowerSeries.map i f) = evalAlongArc i x f := by
  let : UniformSpace k := ⊥
  let : UniformSpace l := ⊥
  let : DiscreteUniformity k := ⟨rfl⟩
  let : DiscreteUniformity l := ⟨rfl⟩
  have hEval : HasEval x := by
    refine ⟨fun j => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hx j), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  have h1 := hasSum_eval₂ (φ := PowerSeries.C.comp (RingHom.id l))
    (continuous_of_discreteTopology) hEval (MvPowerSeries.map i f)
  have h2 := hasSum_eval₂ (φ := PowerSeries.C.comp i) (continuous_of_discreteTopology) hEval f
  change eval₂ (PowerSeries.C.comp (RingHom.id l)) x (MvPowerSeries.map i f) =
    eval₂ (PowerSeries.C.comp i) x f
  simp only [RingHom.comp_apply, RingHom.id_apply, coeff_map] at h1 h2
  exact h1.unique h2

/-- Reducing the actual Witt coefficient extension and applying an arc
over the larger finite field is exactly the original extended-residue
arc evaluation, for every original integral equation or minor. -/
theorem evalAlongArc_witt_coefficient_extension433
    {p : ℕ} [Fact p.Prime] {k l σ : Type*} [Field k] [Field l] [Finite σ]
    (i : k →+* l) (x : σ → PowerSeries l) (hx : ∀ j, PowerSeries.constantCoeff (x j) = 0)
    (f : MvPowerSeries σ (WittVector p k)) :
    evalAlongArc (RingHom.id l) x
      (MvPowerSeries.map (WittVector.constantCoeff : WittVector p l →+* l)
        (MvPowerSeries.map (WittVector.map i) f)) =
      evalAlongArc i x (MvPowerSeries.map (WittVector.constantCoeff : WittVector p k →+* k) f) := by
  have hcoeff : (WittVector.constantCoeff : WittVector p l →+* l).comp (WittVector.map i) =
      i.comp (WittVector.constantCoeff : WittVector p k →+* k) := by
    apply RingHom.ext
    intro x
    exact WittVector.map_coeff i x 0
  rw [MvPowerSeries.map_map, hcoeff, ← MvPowerSeries.map_map]
  exact evalAlongArc_map_source_coefficients433 i x hx _

#print axioms evalAlongArc_map_source_coefficients433
#print axioms evalAlongArc_witt_coefficient_extension433

end LiftingCharZero.PadicFixedDeterminant
