module

public import PresentedArc433
public import CompleteCurveArc

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open IsLocalRing

set_option maxHeartbeats 1800000

/-- Integrality is unchanged by replacing the base ring by an integral
intermediate algebra. Thus the integral closure of the finite Noether
normalization base in the fraction field is the normalization of the curve. -/
theorem integralClosure_toSubring_eq_of_integral {A B K : Type*}
    [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra B K] [Algebra A K]
    [IsScalarTower A B K] [Algebra.IsIntegral A B] :
    (integralClosure A K).toSubring = (integralClosure B K).toSubring := by
  ext x
  change IsIntegral A x ↔ IsIntegral B x
  exact ⟨IsIntegral.tower_top, isIntegral_trans x⟩

/-- The actual one-dimensional complete curve normalization supplies the
normalization input in the transverse arc construction. -/
theorem complete_curve_normalization (p : ℕ) [Fact p.Prime] : CompleteCurveNormalization p := by
  intro R _ _ _ _ _ _ _ hR
  exact complete_curve_powerSeries p hR

/-- A nonzero residue class in a presented complete local domain survives
as a genuinely evaluated multivariate formal series along an actual arc
into the one-variable formal series over a finite residue extension. -/
theorem exists_transverse_formal_arc {p : ℕ} [Fact p.Prime]
    {k σ J : Type} [Field k] [Finite k] [CharP k p] [Finite σ]
    (F : J → MvPowerSeries σ k) (Δ : MvPowerSeries σ k)
    (P : Ideal (MvPowerSeries σ k)) (hP : P = Ideal.span (Set.range F)) [P.IsPrime]
    (hΔ : Δ ∉ P) :
    ∃ (l : Type) (_ : Field l) (_ : Finite l) (ι : k →+* l) (x : σ → PowerSeries l),
      (∀ i, PowerSeries.constantCoeff (x i) = 0) ∧
      (∀ j, evalAlongArc ι x (F j) = 0) ∧ evalAlongArc ι x Δ ≠ 0 :=
  exists_transverse_arc_for_powerSeries_presentation (complete_curve_normalization p) F Δ P hP hΔ

#print axioms integralClosure_toSubring_eq_of_integral
#print axioms complete_curve_normalization
#print axioms exists_transverse_formal_arc

end LiftingCharZero.FormalArc
