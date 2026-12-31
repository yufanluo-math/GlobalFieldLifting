module

public import DedekindValuationProlongation
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.ValuationTransport
public import NewProof.LocalSupport

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Conjugacy of primes above v. At a finite normal level this is ideal
conjugacy. The pointwise membership tests are closed in the Krull
topology, so compactness gives a simultaneous conjugator. -/
noncomputable section
namespace NewProof.Number
open IsDedekindDomain GroundTheory.ProfCoh NumberField LiftingAudit NewProof.Local
open scoped Pointwise Classical
set_option maxRecDepth 4800
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [NumberField K]
local notation "Σ₀" => SeparableClosure K
local notation "G₀" => Gal(SeparableClosure K/K)
variable (v : FinPlace K) (w₁ w₂ : ValuationSubring (SeparableClosure K))
    (h₁ : w₁.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring)
    (h₂ : w₂.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring)

include h₁ h₂

theorem finite_conjugacy (E : IntermediateField K Σ₀) [FiniteDimensional K E] [IsGalois K E] :
    ∃ σ : G₀, ∀ x : E, σ (x : Σ₀) ∈ w₂ ↔ (x : Σ₀) ∈ w₁ := by
  let : NumberField E := NumberField.of_module_finite K E
  have atE (w : ValuationSubring Σ₀)
      (hw : w.comap (algebraMap K Σ₀) = (v.valuation K).valuationSubring) :
      ∃ W : FinPlace E, W.under (𝓞 K) = v ∧ (W.valuation E).valuationSubring =
        w.comap (algebraMap E Σ₀) := by
    apply exists_place_above_of_valuationProlongation (K:=K) v
    rw [ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq K E Σ₀,hw]
  obtain ⟨W,a,e⟩ := atE w₁ h₁
  obtain ⟨W',a',e'⟩ := atE w₂ h₂
  let : IsGaloisGroup Gal(E/K) (𝓞 K) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ K E
  have : W.asIdeal.LiesOver v.asIdeal := by rw [← a]; exact ⟨rfl⟩
  have : W'.asIdeal.LiesOver v.asIdeal := by rw [← a']; exact ⟨rfl⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal W.asIdeal W'.asIdeal Gal(E/K)
  have act : W' = smulPlace g W := HeightOneSpectrum.ext hg.symm
  obtain ⟨σ,hs⟩ := AlgEquiv.restrictNormalHom_surjective Σ₀ g
  refine ⟨σ,fun x => ?_⟩
  have ev : algebraMap E Σ₀ (g x) = σ (algebraMap E Σ₀ x) := by
    rw [← hs]
    exact AlgEquiv.restrictNormal_commutes σ E x
  change σ (algebraMap E Σ₀ x) ∈ w₂ ↔ algebraMap E Σ₀ x ∈ w₁
  rw [← ev]
  change g x ∈ w₂.comap (algebraMap E Σ₀) ↔ x ∈ w₁.comap (algebraMap E Σ₀)
  rw [← e,← e',act]
  exact (congrArg (fun z => z ≤ 1) (valuation_smulPlace g W x)).to_iff

/-- A simultaneous conjugator for all algebraic elements. -/
theorem conjugacy : ∃ g : G₀, g • w₁ = w₂ := by
  let C (x : Σ₀) : Set G₀ := {g | g x ∈ w₂ ↔ x ∈ w₁}
  have closed (x : Σ₀) : IsClosed (C x) := by
    let F := IntermediateField.adjoin K ({x} : Set Σ₀)
    let : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    let E := IntermediateField.normalClosure K F Σ₀
    let y : E := ⟨x,IntermediateField.le_normalClosure F (IntermediateField.mem_adjoin_simple_self K x)⟩
    let A : Set Gal(E/K) := {g | algebraMap E Σ₀ (g y) ∈ w₂ ↔ x ∈ w₁}
    have pre : C x = (AlgEquiv.restrictNormalHom E : G₀ → _) ⁻¹' A := by
      ext g
      change (g x ∈ w₂ ↔ x ∈ w₁) ↔ (algebraMap E Σ₀ ((AlgEquiv.restrictNormalHom E g) y) ∈ w₂ ↔ x ∈ w₁)
      rw [show algebraMap E Σ₀ ((AlgEquiv.restrictNormalHom E g) y) = g x from
        AlgEquiv.restrictNormal_commutes g E y]
    rw [pre]
    exact (isClosed_discrete A).preimage (InfiniteGalois.restrictNormalHom_continuous E)
  by_contra hnone
  have hempty : (Set.univ ∩ ⋂ x, C x : Set G₀) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    have eq (x : Σ₀) : g x ∈ w₂ ↔ x ∈ w₁ := Set.mem_iInter.mp hg.2 x
    apply hnone
    refine ⟨g,?_⟩
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g.symm x ∈ w₁ ↔ x ∈ w₂
    simpa only [g.apply_symm_apply] using (eq (g.symm x)).symm
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subfamily_closed C closed hempty
  let F := IntermediateField.adjoin K (s : Set Σ₀)
  let : Finite (s : Set Σ₀) := s.finite_toSet.to_subtype
  let : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E := IntermediateField.normalClosure K F Σ₀
  obtain ⟨σ,hσ⟩ := finite_conjugacy v w₁ w₂ h₁ h₂ E
  have ok : σ ∈ (Set.univ ∩ ⋂ x ∈ s, C x : Set G₀) := by
    refine ⟨Set.mem_univ _, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    exact hσ ⟨x,IntermediateField.le_normalClosure F (IntermediateField.subset_adjoin K (s : Set Σ₀) hx)⟩
  rw [hs] at ok
  exact ok

#print axioms conjugacy

end NewProof.Number
end
