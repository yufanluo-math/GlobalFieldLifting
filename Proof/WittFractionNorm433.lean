module

public import DvrFractionNorm433
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section


noncomputable section

open scoped WithZero

namespace LiftingCharZero.PadicFixedDeterminant

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "K" => FractionRing W
local notation "m" => IsDiscreteValuationRing.maximalIdeal W

/-- The actual Witt fraction field's norm associated to the Witt prime. -/
@[instance_reducible]
def wittFractionNorm433 : NontriviallyNormedField K := dvrFractionNorm433 W K

local instance : NontriviallyNormedField K := wittFractionNorm433 p k
local instance : TopologicalSpace K :=
  (wittFractionNorm433 p k).toMetricSpace.toUniformSpace.toTopologicalSpace

theorem wittFraction_isUltrametric433 : IsUltrametricDist K :=
  dvrFraction_isUltrametric433 W K

local instance : IsUltrametricDist K := wittFraction_isUltrametric433 p k

/-- The Witt vectors are the actual closed unit ball of their fraction field. -/
def wittFraction_unitBallEquiv433 : W ≃+* ultrametricIntegralRing433 K :=
  dvrFraction_unitBallEquiv433 W K

@[simp] theorem wittFraction_unitBallEquiv_coe433 (r : W) :
    (wittFraction_unitBallEquiv433 p k r : K) = algebraMap W K r :=
  dvrFraction_unitBallEquiv_coe433 W K r

theorem wittFraction_norm_prime_lt_one433 : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap W K)]
  exact dvrFraction_norm_uniformizer_lt_one433 W K (WittVector.irreducible (k := k) p)

/-- The actual Witt prime ideal defines the topology of this unit ball. -/
theorem wittFraction_unitBall_isAdic433 :
    IsAdic ((Ideal.span ({(p : W)} : Set W)).map (wittFraction_unitBallEquiv433 p k)) := by
  rw [← (WittVector.irreducible (k := k) p).maximalIdeal_eq]
  exact dvrFraction_unitBall_isAdic433 W K

theorem wittFraction_unitBall_continuous433 [TopologicalSpace W] [IsTopologicalRing W]
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) :
    Continuous (wittFraction_unitBallEquiv433 p k) :=
  dvrFraction_unitBall_continuous433 W K (by
    change IsAdic (IsLocalRing.maximalIdeal W)
    rwa [(WittVector.irreducible (k := k) p).maximalIdeal_eq])

/-- The normed fraction field is complete for the Witt prime's adic norm. -/
theorem wittFraction_complete433 : CompleteSpace K :=
  dvrFraction_complete433 W K (by
    change IsAdicComplete (IsLocalRing.maximalIdeal W) W
    rw [(WittVector.irreducible (k := k) p).maximalIdeal_eq]
    infer_instance)

#print axioms wittFractionNorm433
#print axioms wittFraction_isUltrametric433
#print axioms wittFraction_unitBallEquiv433
#print axioms wittFraction_unitBallEquiv_coe433
#print axioms wittFraction_norm_prime_lt_one433
#print axioms wittFraction_unitBall_isAdic433
#print axioms wittFraction_unitBall_continuous433
#print axioms wittFraction_complete433

end LiftingCharZero.PadicFixedDeterminant
