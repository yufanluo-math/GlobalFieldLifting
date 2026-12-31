module

public import IntegralPowerSeriesTranslation
public import FormalJacobianTranslation433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {σ S : Type*} [CommRing S]

/-- Use the native formal derivative shared by the analytic-chart proof. -/
abbrev formalPartialDerivative (i : σ) (f : MvPowerSeries σ S) : MvPowerSeries σ S :=
  MvPowerSeries.pderiv (R := S) i f

theorem coeff_formalPartialDerivative (i : σ) (f : MvPowerSeries σ S) (d : σ →₀ ℕ) :
    coeff d (formalPartialDerivative i f) =
      coeff (d + Finsupp.single i 1) f * ((d i + 1 : ℕ) : S) := by
  simpa only [Nat.cast_add, Nat.cast_one] using (MvPowerSeries.coeff_pderiv (i := i) f d)

theorem formalPartialDerivative_coe (i : σ) (p : MvPolynomial σ S) :
    formalPartialDerivative i (p : MvPowerSeries σ S) =
      (MvPolynomial.pderiv i p : MvPowerSeries σ S) :=
  MvPowerSeries.pderiv_coe p

variable {T : Type*} [NormedCommRing T]
variable [CompleteSpace T] [IsLinearTopology T T] [IsLinearTopology Tᵐᵒᵖ T]

/-- The translated first coefficient uses the same derivative in the
quantitative Hensel proof and in the analytic chart. -/
theorem translatedLinearCoeff_eq_eval_formalPartialDerivative
    (i : σ) (a : σ → T) (ha : HasEval a) (f : MvPowerSeries σ T) :
    translatedLinearCoeff f a ha i = eval₂ (RingHom.id T) a (formalPartialDerivative i f) :=
  translatedLinearCoeff_eq_eval_native_pderiv i a ha f

#print axioms coeff_formalPartialDerivative
#print axioms formalPartialDerivative_coe
#print axioms translatedLinearCoeff_eq_eval_formalPartialDerivative

end LiftingCharZero.PadicFixedDeterminant
