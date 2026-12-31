module

public import ValuationInertiaPullback
public import ActualAdicUnramifiedQuotient

@[expose] public section


/-! The marked residue-kernel inertia is carried by the canonical
completion restriction to the global valuation inertia at the
literal pullback valuation. -/
noncomputable section
namespace LiftingAudit.NativeInertiaSupportComparison

open IsDedekindDomain IsLocalRing
open ActualAdicUnramifiedQuotient ActualAdicArithmeticFrobenius SpectralAdicProlongation
open FunctionFieldRestrictedLocalization ValuationInertiaPullback

set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false

universe u
variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "ι" => closureEmbedding K R v
local notation "r" => residueQuotient K v
local notation "l" => absoluteLocalization K R v

theorem mapped_native_inertia_le_pullback :
    (MonoidHom.ker r).map (l).toMonoidHom ≤ inertia K ((w).comap (ι).toRingHom) := by
  rintro _ ⟨g, hg, rfl⟩
  let τ := toDecomposition K v g
  have ht : τ ∈ (w).inertiaSubgroup F :=
    (residueQuotient_eq_one_iff K v g).mp (MonoidHom.mem_ker.mp hg)
  obtain ⟨σ, hσ, hI⟩ := inertia_restrict w (ι).toRingHom (l g) τ
    (absoluteLocalization_apply K R v g) ht
  exact ⟨σ, hI, hσ⟩

#print axioms mapped_native_inertia_le_pullback

end LiftingAudit.NativeInertiaSupportComparison
