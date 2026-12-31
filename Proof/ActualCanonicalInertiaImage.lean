module

public import ActualInertiaFromDecomposition
public import ActualDecompositionCompactness
public import ActualFiniteDecompositionLift

@[expose] public section


/-! Exact equality of the native completion residue-kernel image with
the global valuation-defined inertia at the chosen prolongation. -/
noncomputable section

namespace LiftingAudit.ActualCanonicalInertiaImage

open IsDedekindDomain IsLocalRing
open ActualAdicUnramifiedQuotient SpectralAdicProlongation FunctionFieldRestrictedLocalization
open ActualInertiaFromDecomposition ActualDecompositionCompactness ActualFiniteDecompositionLift

set_option quotPrecheck false
set_option maxHeartbeats 2300000

universe u
variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "Ω" => SeparableClosure K
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "ι" => (closureEmbedding K R v).toRingHom
local notation "w₀" => (w).comap ι
local notation "ρ" => residueQuotient K v
local notation "ℓ" => absoluteLocalization K R v

theorem actual_native_inertia_image_eq :
    (MonoidHom.ker ρ).map (ℓ).toMonoidHom = inertia K w₀ :=
  actual_native_inertia_image_eq_of_decomposition_lifts K v fun σ =>
    exists_actual_absolute_lift_of_finite_lifts K v σ.val
      (actual_finite_decomposition_lift K v σ)

theorem actual_native_inertia_value_coverage {A : Type*} (f : Gal(Ω/K) → A)
    (g : inertia K w₀) :
    ∃ z : MonoidHom.ker ρ, f g.val = f (ℓ z.val) := by
  obtain ⟨z, hz, hzEq⟩ := (actual_native_inertia_image_eq K v).ge g.property
  exact ⟨⟨z, hz⟩, congrArg f hzEq.symm⟩

#print axioms actual_native_inertia_image_eq
#print axioms actual_native_inertia_value_coverage

end LiftingAudit.ActualCanonicalInertiaImage
