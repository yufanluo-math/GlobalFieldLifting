module

public import NewProof.DiagonalFixed
public import DVRComplexUniformBound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A uniform bound for invariants and their eventual length

This uses no finite generation assumption on the acting subgroup.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit

universe u
variable {R E : Type u} {I G : Type*} [Fintype I] [DecidableEq I]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field E] [Algebra R E] [IsFractionRing R E]
  (π : R) (hπ : Irreducible π) (A : G → Matrix I I R)

include hπ in
theorem uniform_fixed_bound (h : ∀ x ∈ Fixed A E, x = 0) :
    ∃ c : ℕ, ∀ (S : Type u) [CommRing S] [Algebra R S], ∀ x ∈ Fixed A S,
      (algebraMap R S π)^c • x = 0 := by
  classical
  obtain ⟨T, hT⟩ := fixed_matrix.{u} A
  let B : Matrix T I R := Matrix.of fun t => t.val
  let Z : Matrix I I R := 0
  have he : LinearMap.range (Z.map (algebraMap R E)).toLin' =
      LinearMap.ker (B.map (algebraMap R E)).toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      simp [Z]
    · intro x hx
      have hx0 := h x ((hT E x).mp (LinearMap.mem_ker.mp hx))
      exact hx0.symm ▸ Submodule.zero_mem _
  obtain ⟨c, hc⟩ := uniform_dvr_matrix_kernel_annihilator π hπ Z B he
  refine ⟨c, fun S _ _ x hx => ?_⟩
  obtain ⟨v, hv⟩ := hc (algebraMap R S) x ((hT S x).mpr hx)
  simpa [Z] using hv.symm

include hπ in
theorem uniform_fixed_and_length (h : ∀ x ∈ Fixed A E, x = 0) :
    ∃ c : ℕ, (∀ n, ∀ x ∈ Fixed A (PrincipalAdicQuotient π n),
      (principalAdicMk π n π)^c • x = 0) ∧
      ∀ n ≥ c, Module.length R (Fixed A (PrincipalAdicQuotient π n)) =
        Module.length R (Fixed A (PrincipalAdicQuotient π c)) := by
  obtain ⟨c, hc⟩ := uniform_fixed_bound π hπ A h
  exact ⟨c, fun n => hc (PrincipalAdicQuotient π n),
    fixed_length π A hπ.ne_zero c (fun n => hc (PrincipalAdicQuotient π n))⟩

#print axioms uniform_fixed_and_length
end NewProof.Diagonal
