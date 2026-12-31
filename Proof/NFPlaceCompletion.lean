module

public import ActualNumberFieldPadicCompletion433
public import GroundTheory.GlobalFields.LocalFieldAtPlace
public import GroundTheory.LocalFields.Uniqueness
public import GroundTheory.LocalFields.Examples

@[expose] public section


/-! The standard completion at a prime of a number field above p carries
a finite p-adic scalar structure compatible with its original valuation.
Compatibility follows from the topology of the actual scalar embedding. -/

noncomputable section

namespace LiftingAudit.NFPlace

open IsDedekindDomain _root_.NumberField GroundTheory.LocalField ValuativeRel
open scoped Padic
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200

variable {p : ℕ} [Fact p.Prime]

/-- Continuity of the scalar map gives the required valuation comparison.
The source is a one-dimensional space over itself, so a continuous scalar
action makes the embedding a closed embedding. -/
theorem extension_of_continuous {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Algebra ℚ_[p] F]
    (hc : Continuous (algebraMap ℚ_[p] F)) : ValuativeExtension ℚ_[p] F := by
  let : ContinuousSMul ℚ_[p] F := continuousSMul_of_algebraMap _ _ hc
  let : T2Space F := t2Space_of_isNonarchimedeanLocalField F
  have h : Topology.IsClosedEmbedding (algebraMap ℚ_[p] F) :=
    LinearMap.isClosedEmbedding_of_injective (f := Algebra.linearMap ℚ_[p] F)
      (LinearMap.ker_eq_bot.mpr (algebraMap ℚ_[p] F).injective)
  refine ⟨vle_map_iff_of_valuation_lt_one_iff (algebraMap ℚ_[p] F) ?_⟩
  intro z
  rw [← GroundTheory.LocalField.tendsto_pow_atTop_nhds_zero_iff,
    ← GroundTheory.LocalField.tendsto_pow_atTop_nhds_zero_iff, h.isInducing.tendsto_nhds_iff]
  simp only [Function.comp_def, map_pow, map_zero]

variable {K : Type} [Field K] [NumberField K]

theorem prime_below (v : HeightOneSpectrum (𝓞 K)) (p : Nat.Primes)
    (hv : (p.val : 𝓞 K) ∈ v.asIdeal) :
    v.under (𝓞 ℚ) = (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p := by
  let u := v.under (𝓞 ℚ)
  let q := Rat.HeightOneSpectrum.primesEquiv u
  have hu : (p.val : 𝓞 ℚ) ∈ u.asIdeal := by
    change algebraMap (𝓞 ℚ) (𝓞 K) (p.val : 𝓞 ℚ) ∈ v.asIdeal
    rwa [map_natCast]
  have h : q.val ∣ p.val := by
    change Rat.HeightOneSpectrum.natGenerator u ∣ p.val
    rwa [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
      ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) p.val, Ideal.apply_mem_of_equiv_iff]
  apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  rw [Equiv.apply_symm_apply]
  exact Subtype.ext ((p.property.dvd_iff_eq q.property.ne_one).mp h).symm

theorem number_field_completion (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime]
    (hv : (p : 𝓞 K) ∈ v.asIdeal) :
    ∃ A : Algebra ℚ_[p] (v.adicCompletion K), letI := A
      FiniteDimensional ℚ_[p] (v.adicCompletion K) ∧ ValuativeExtension ℚ_[p] (v.adicCompletion K) := by
  let pp : Nat.Primes := ⟨p, Fact.out⟩
  let u := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm pp
  have hu : v.under (𝓞 ℚ) = u := prime_below v pp hv
  let : v.asIdeal.LiesOver u.asIdeal := by
    rw [← hu]
    exact ⟨rfl⟩
  let Q := u.adicCompletion ℚ
  let F := v.adicCompletion K
  let : Algebra ℚ Q := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ u
  let e : ℚ_[p] ≃A[ℚ] Q := Padic.adicCompletionEquiv (𝓞 ℚ) pp
  let m := numberFieldAdicCompletionMap433 u v
  let : Algebra Q F := m.toAlgebra
  let : Algebra Q ℚ_[p] := e.symm.toRingEquiv.toRingHom.toAlgebra
  let A : Algebra ℚ_[p] F := (m.comp e.toRingEquiv.toRingHom).toAlgebra
  let : Algebra ℚ_[p] F := A
  let : IsScalarTower Q ℚ_[p] F := IsScalarTower.of_algebraMap_eq fun x => by
    change m x = m (e (e.symm x))
    rw [e.apply_symm_apply]
  let : Module.Finite Q F := numberFieldAdicCompletionMap_finite433 u v
  have hc : Continuous (algebraMap ℚ_[p] F) :=
    (numberFieldAdicCompletionMap_continuous433 u v).comp e.continuous
  exact ⟨A, Module.Finite.of_restrictScalars_finite Q ℚ_[p] F, extension_of_continuous hc⟩

#print axioms extension_of_continuous
#print axioms prime_below
#print axioms number_field_completion

end LiftingAudit.NFPlace
