module

public import UltrametricIntegralRing433
public import IntegralMonomialTaylor

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

/-- Reuse the same actual valuation subring as the analytic chart package. -/
abbrev ultrametricIntegralRing (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K :=
  ultrametricIntegralRing433 K

theorem norm_integral_element (K : Type*) [NormedField K] [IsUltrametricDist K]
    (x : ultrametricIntegralRing K) : ‖x‖ ≤ 1 := norm_integral_element433 K x

#print axioms ultrametricIntegralRing
#print axioms norm_integral_element

end LiftingCharZero.PadicFixedDeterminant
