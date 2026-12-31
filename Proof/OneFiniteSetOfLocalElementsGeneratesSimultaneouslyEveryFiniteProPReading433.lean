module

public import FiniteCharactersOfTheLocalResidualKernelDetectEveryMaximalSubgroupOfAPGroup433
public import TheOriginalLocalProPKernelKillsEveryIntegralRepresentationTrivialOnResidualMatrices433

@[expose] public section

noncomputable section
namespace LiftingAudit
set_option Elab.async false
set_option maxHeartbeats 1000000
variable (H : Type) [Group H] [TopologicalSpace H] (p : ℕ) [Fact p.Prime]
local notation "chars" => {χ : H →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ χ ≠ 1}
/-- Chosen on the original residual kernel before all finite precision
quotients. One finite set surjects onto every finite p-group reading. -/
theorem oneFiniteSetOfLocalElementsGeneratesSimultaneouslyEveryFiniteProPReading433
    [Finite (chars)] :
    ∃ S:Finset H, ∀ (Q : Type) [Group Q] [Finite Q] (f:H →* Q), Function.Surjective f →
      IsLocallyConstant f → IsPGroup p Q → (Subgroup.closure (S:Set H)).map f=⊤ := by
  classical
  have detect (χ:chars) : ∃ x,χ.val x≠1 := by
    by_contra! h
    exact χ.property.2 (MonoidHom.ext h)
  choose witness hw using detect
  let S := (Set.finite_range witness).toFinset
  refine ⟨S,?_⟩
  intro Q _ _ f onto lc pq
  rcases eq_top_or_exists_le_coatom ((Subgroup.closure (S:Set H)).map f) with ok | ⟨M,hm,inM⟩
  · exact ok
  obtain ⟨ζ,sur,ker⟩ := finiteCharactersOfTheLocalResidualKernelDetectEveryMaximalSubgroupOfAPGroup433 p pq M hm
  have ne : ζ.comp f ≠ 1 := by
    intro one
    have all (x:Q) : x∈M := by
      obtain ⟨y,rfl⟩ := onto x
      rw [←ker]
      exact DFunLike.congr_fun one y
    exact hm.1 (eq_top_iff.mpr (fun x _ => all x))
  let χ : chars := ⟨ζ.comp f, lc.comp ζ,ne⟩
  have mem : witness χ∈S := (Set.finite_range witness).mem_toFinset.mpr ⟨χ,rfl⟩
  have bad := inM (show f (witness χ)∈(Subgroup.closure (S:Set H)).map f from
    ⟨witness χ,Subgroup.subset_closure mem,rfl⟩)
  rw [←ker] at bad
  exact False.elim (hw χ bad)
#print axioms oneFiniteSetOfLocalElementsGeneratesSimultaneouslyEveryFiniteProPReading433
end LiftingAudit
