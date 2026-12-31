module

public import GroundTheory.LocalFields.MaximalUnramifiedIntegers
public import GroundTheory.LocalFields.WildInertia

@[expose] public section


/-! The actual inertia moves a root of a uniformizer through its
root-of-unity multiples. Eisenstein is used over the maximal
unramified subfield, where the original uniformizer stays a uniformizer. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.LocalField IsLocalRing IsDiscreteValuationRing
  ValuativeRel IntermediateField Polynomial

set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1200000

section Irreducibility

variable {R E : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]

theorem radical_uniformizer_irreducible (n : ℕ) (hn : 0 < n) (π : R)
    (hπ : Irreducible π) : Irreducible (X ^ n - C (algebraMap R E π)) := by
  let P : Ideal R := IsLocalRing.maximalIdeal R
  have hP : P ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hπmem : π ∈ P := by
    change π ∈ IsLocalRing.maximalIdeal R
    rw [hπ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self π
  have hπnot : π ∉ P ^ 2 := by
    change π ∉ (IsLocalRing.maximalIdeal R) ^ 2
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hd
    have hh := (_root_.pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).1
      (by simpa only [pow_one] using hd : π ^ 2 ∣ π ^ 1)
    omega
  have hEis := isEisensteinAt_X_pow_sub_C hP hn hπmem hπnot
  have hMonic := monic_X_pow_sub_C π hn.ne'
  have hPrimitive := hMonic.isPrimitive
  have hIrred := hEis.irreducible (IsLocalRing.maximalIdeal.isMaximal R).isPrime
    hPrimitive (by rw [natDegree_X_pow_sub_C]; exact hn)
  have hMap := (hPrimitive.irreducible_iff_irreducible_map_fraction_map (K := E)).mp hIrred
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using hMap

end Irreducibility

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

local notation "Unr" => maximalUnramifiedExtension K Ω

/-- For every nth root of unity, an actual inertia element multiplies
the chosen nth root of a uniformizer by that root of unity. -/
theorem localInertia_moves_uniformizer_root (n : ℕ) (hn : 0 < n) (π : 𝒪[K])
    (hπ : Irreducible π) (γ ξ : Ω) (hγ : γ ^ n = algebraMap K Ω (π : K))
    (hξ : ξ ^ n = 1) :
    ∃ τ : Gal(Ω/K), τ ∈ inertiaGroup K Ω ∧ τ γ = ξ * γ := by
  let πu : 𝒪[Unr] := algebraMap 𝒪[K] 𝒪[Unr] π
  have hπu : Irreducible πu := irreducible_algebraMap_uniformizer (K := K) (Ω := Ω) hπ
  let f : (Unr)[X] := X ^ n - C (πu : Unr)
  have hMonic : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hIrred : Irreducible f := radical_uniformizer_irreducible (E := Unr) n hn πu hπu
  have hcoeff : algebraMap Unr Ω (πu : Unr) = algebraMap K Ω (π : K) :=
    coe_algebraMap_integer_intermediateField Unr π
  have hr (z : Ω) (hz : z ^ n = algebraMap K Ω (π : K)) : aeval z f = 0 := by
    simp only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact hz.trans hcoeff.symm
  have hξγ : (ξ * γ) ^ n = algebraMap K Ω (π : K) := by
    rw [mul_pow, hξ, one_mul, hγ]
  have hm : minpoly Unr γ = f := (minpoly.eq_of_irreducible_of_monic hIrred (hr γ hγ) hMonic).symm
  have hr' : aeval (ξ * γ) (minpoly Unr γ) = 0 := by
    rw [hm]
    exact hr _ hξγ
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := Unr)
    (Algebra.IsAlgebraic.isAlgebraic γ) hr'
  let τk : Gal(Ω/K) := τ.restrictScalars K
  have hτI : τk ∈ inertiaGroup K Ω := by
    rw [inertiaGroup, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact τ.commutes (⟨x, hx⟩ : Unr)
  exact ⟨τk, hτI, hτ⟩

#print axioms radical_uniformizer_irreducible
#print axioms localInertia_moves_uniformizer_root

end LiftingAudit
