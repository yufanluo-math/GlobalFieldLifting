module

public import CompactComplexUniformBound
public import CompactComplexRationalSplit

@[expose] public section


/-! A single power of the uniformizer kills middle cohomology of all
base changes of a finite matrix complex exact over the fraction field. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R E I J K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem uniform_dvr_matrix_kernel_annihilator (π : R) (hπ : Irreducible π)
    (A : Matrix J I R) (B : Matrix K J R)
    (h : LinearMap.range (A.map (algebraMap R E)).toLin' = LinearMap.ker (B.map (algebraMap R E)).toLin') :
    ∃ b : ℕ, ∀ {S : Type*} [CommRing S] (φ : R →+* S) (x : J → S),
      B.map φ *ᵥ x = 0 → ∃ y : I → S, A.map φ *ᵥ y = (φ π) ^ b • x := by
  obtain ⟨s, t, hst⟩ := exact_matrices_over_field_split_middle _ _ h
  obtain ⟨a, s₀, t₀, hane, ha⟩ := integral_matrix_contraction_up_to_scalar A B s t hst
  obtain ⟨b, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hane hπ
  refine ⟨b, fun {S} _ φ x hx => ?_⟩
  obtain ⟨y, hy⟩ := matrix_contraction_annihilator_baseChange φ A B s₀ t₀ _ ha x hx
  let u' := Units.map (φ.toMonoidHom) u
  refine ⟨(↑u'⁻¹ : S) • y, ?_⟩
  rw [Matrix.mulVec_smul, hy, smul_smul, map_mul, map_pow]
  change (↑u'⁻¹ * (↑u' * (φ π) ^ b)) • x = _
  rw [← mul_assoc, Units.inv_mul, one_mul]

#print axioms uniform_dvr_matrix_kernel_annihilator

end LiftingAudit
