module

public import WittFractionNorm433
public import SpectralIntegralClosureComparison433
public import WittLiftCoefficientCompatibility433

@[expose] public section


noncomputable section

namespace LiftingAudit

open LiftingCharZero.PadicFixedDeterminant

universe u w

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p]
variable (E : Type w) [Field E] [Algebra (wittBaseField p k) E]
  [Module.Finite (wittBaseField p k) E]

local notation "W" => WittVector p k
local notation "K" => wittBaseField p k

local instance : NontriviallyNormedField K := wittFractionNorm433 p k
local instance : TopologicalSpace K :=
  (wittFractionNorm433 p k).toMetricSpace.toUniformSpace.toTopologicalSpace
local instance : IsUltrametricDist K := wittFraction_isUltrametric433 p k
local instance : CompleteSpace K := wittFraction_complete433 p k

/-- Keep the actual Witt base of the selected spectral norm in the field type. -/
def WittFiniteSpectralCarrier433 (_p : ℕ) (_k : Type*) (E : Type*) := E

local notation "Eᵥ" => WittFiniteSpectralCarrier433 p k E

instance : Field Eᵥ := ‹Field E›
instance : Algebra K Eᵥ := ‹Algebra K E›
instance : Module.Finite K Eᵥ := ‹Module.Finite K E›

/-- The spectral norm on the actual finite extension, taken over the norm
of the actual Witt fraction field. -/
@[instance_reducible]
def wittFiniteExtensionNorm433 : NontriviallyNormedField Eᵥ :=
  spectralNorm.nontriviallyNormedField K Eᵥ

instance : NontriviallyNormedField Eᵥ := wittFiniteExtensionNorm433 p k E

theorem wittFiniteExtension_isUltrametric433 : IsUltrametricDist Eᵥ :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (show IsNonarchimedean (spectralNorm K Eᵥ) from isNonarchimedean_spectralNorm)

instance : IsUltrametricDist Eᵥ := wittFiniteExtension_isUltrametric433 p k E

theorem wittFiniteExtension_complete433 : CompleteSpace Eᵥ := spectralNorm.completeSpace K Eᵥ

instance : CompleteSpace Eᵥ := wittFiniteExtension_complete433 p k E

theorem wittFiniteExtension_norm_prime_lt_one433 : ‖(p : Eᵥ)‖ < 1 := by
  rw [← map_natCast (algebraMap K Eᵥ)]
  change spectralNorm K Eᵥ (algebraMap K Eᵥ (p : K)) < 1
  rw [spectralNorm_extends]
  exact wittFraction_norm_prime_lt_one433 p k

private theorem wittFiniteExtension_algebraMap_norm433 (a : K) :
    ‖algebraMap K Eᵥ a‖ = ‖a‖ :=
  spectralNorm_extends a

/-- Witt coefficients are included through the two actual algebra maps
and land in the target closed unit ball. -/
def wittFiniteExtension_integerMap433 : W →+* ultrametricIntegralRing433 Eᵥ :=
  ((algebraMap K Eᵥ).comp (algebraMap W K)).codRestrict _ fun a => by
    change ‖algebraMap K Eᵥ (algebraMap W K a)‖ ≤ 1
    rw [wittFiniteExtension_algebraMap_norm433 p k E, ← wittFraction_unitBallEquiv_coe433 p k a]
    exact norm_integral_element433 K (wittFraction_unitBallEquiv433 p k a)

theorem wittFiniteExtension_integerMap_continuous433
    [TopologicalSpace W] [IsTopologicalRing W]
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) :
    Continuous (wittFiniteExtension_integerMap433 p k E) := by
  have hs : Isometry (algebraMap K Eᵥ) := Isometry.of_dist_eq fun x y => by
    simpa only [dist_eq_norm, ← map_sub] using wittFiniteExtension_algebraMap_norm433 p k E (x - y)
  have hw : Continuous (algebraMap W K) := by
    have hval : Continuous (fun x : ultrametricIntegralRing433 K => (x : K)) :=
      continuous_subtype_val
    simpa only [Function.comp_def, wittFraction_unitBallEquiv_coe433] using
      (hval.comp (wittFraction_unitBall_continuous433 p k hW))
  exact (hs.continuous.comp hw).subtype_mk _

/-- The actual global theorem's Witt coefficient integers coincide with
the unit ball used by the local analytic diagram. -/
def wittFiniteExtension_integerEquiv433 :
    wittCoefficientIntegers p k E ≃+* ultrametricIntegralRing433 Eᵥ := by
  let : Algebra W Eᵥ := wittAlgebraOfExtension p k E
  let : IsScalarTower W K Eᵥ := IsScalarTower.of_algebraMap_eq' rfl
  exact spectral_unitBall_integralClosure_equiv433 (E := Eᵥ)
    (wittFraction_unitBallEquiv433 p k) (fun r => (wittFraction_unitBallEquiv_coe433 p k r).symm)
    (fun _ => rfl)

variable [CharZero E]

instance : CharZero Eᵥ := ‹CharZero E›

/-- An actual finite extension of the actual Witt fraction field has a
coefficient object with its compatible residue map. -/
theorem wittFiniteExtension_compatibleLiftCoefficients433 :
    ∃ C : WittLiftCoefficients.{u,w} p k, C.field = E ∧ C.compatibleResidue p k :=
  compatibleWittLiftCoefficients_of_norm_ring_equiv433 Eᵥ (wittFiniteExtension_integerEquiv433 p k E)

#print axioms wittFiniteExtensionNorm433
#print axioms wittFiniteExtension_isUltrametric433
#print axioms wittFiniteExtension_complete433
#print axioms wittFiniteExtension_norm_prime_lt_one433
#print axioms wittFiniteExtension_integerMap433
#print axioms wittFiniteExtension_integerMap_continuous433
#print axioms wittFiniteExtension_integerEquiv433
#print axioms wittFiniteExtension_compatibleLiftCoefficients433

end LiftingAudit
