module

public import ActualPullbackResidueSurjective

@[expose] public section


/-! A lift of an actual decomposition element along completion is in
native inertia whenever the original element is in valuation inertia. -/
noncomputable section

namespace LiftingAudit.ActualInertiaFromDecomposition

open IsDedekindDomain IsLocalRing
open ActualAdicUnramifiedQuotient ActualAdicArithmeticFrobenius SpectralAdicProlongation
open FunctionFieldRestrictedLocalization NativeInertiaSupportComparison
open ValuationInertiaPullback ActualPullbackResidueSurjective

set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

universe u
variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "ι" => (closureEmbedding K R v).toRingHom
local notation "w₀" => (w).comap ι
local notation "ρ" => residueQuotient K v
local notation "ℓ" => absoluteLocalization K R v

theorem native_inertia_of_lift_of_valuation_inertia (g : Gal(SeparableClosure F/F))
    (hg : ℓ g ∈ inertia K w₀) : g ∈ MonoidHom.ker ρ := by
  obtain ⟨σ, hσ, hℓ⟩ := hg
  let τ := toDecomposition K v g
  apply MonoidHom.mem_ker.mpr
  apply (residueQuotient_eq_one_iff K v g).mpr
  let et := MulSemiringAction.toRingAut ((w).decompositionSubgroup F) (ResidueField w)
  change et τ = 1
  apply RingEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := actual_pullback_residue_surjective K v y
  obtain ⟨z, rfl⟩ := residue_surjective (R := w₀) x
  let θ := pullbackIntegerMap w ι
  change et τ (ResidueField.map θ (residue w₀ z)) = _
  rw [ResidueField.map_residue]
  change residue w (τ • θ z) = residue w (θ z)
  have hθ : θ (σ • z) = τ • θ z := by
    apply Subtype.ext
    change ι (σ.val z.val) = g (ι z.val)
    rw [show σ.val = ℓ g from hℓ]
    exact absoluteLocalization_apply K R v g z.val
  rw [← hθ, ← ResidueField.map_residue, ← ResidueField.map_residue]
  let es := MulSemiringAction.toRingAut ((w₀).decompositionSubgroup K) (ResidueField w₀)
  change ResidueField.map θ (es σ (residue w₀ z)) = _
  rw [show es σ = 1 from hσ]
  rfl

theorem actual_native_inertia_image_eq_of_decomposition_lifts
    (hLift : ∀ σ : (w₀).decompositionSubgroup K, ∃ g, ℓ g = σ.val) :
    (MonoidHom.ker ρ).map (ℓ).toMonoidHom = inertia K w₀ := by
  apply le_antisymm (mapped_native_inertia_le_pullback K v)
  intro x hx
  obtain ⟨σ, hσ, rfl⟩ := hx
  obtain ⟨g, hg⟩ := hLift σ
  exact ⟨g, native_inertia_of_lift_of_valuation_inertia K v g (hg.symm ▸ ⟨σ, hσ, rfl⟩), hg⟩

#print axioms native_inertia_of_lift_of_valuation_inertia
#print axioms actual_native_inertia_image_eq_of_decomposition_lifts

end LiftingAudit.ActualInertiaFromDecomposition
