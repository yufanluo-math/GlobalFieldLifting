module

public import SimpleTypeIsotypicSpan

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

variable {R X : Type*} [Ring R] [AddCommGroup X] [Module R X]

/-- Applying the same semilinear equivalence to source and target
transports ordinary linear Hom spans to ordinary linear Hom spans. -/
private theorem simpleTypeHomSpan_map_semilinear_le {σ τ : R →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗ[σ] X) (S : Submodule R X) :
    (simpleTypeHomSpan R X S).map e.toLinearMap ≤
      simpleTypeHomSpan R X (S.map e.toLinearMap) := by
  let es := e.submoduleMap S
  unfold simpleTypeHomSpan
  rw [Submodule.map_iSup]
  apply iSup_le
  intro f
  let F : S.map e.toLinearMap →ₗ[R] X :=
    { toFun := fun x => e (f (es.symm x))
      map_add' := by simp
      map_smul' := fun r x => by
        change e (f (es.symm (r • x))) = r • e (f (es.symm x))
        rw [es.symm.map_smulₛₗ, f.map_smul, e.map_smulₛₗ]
        rw [RingHomInvPair.comp_apply_eq₂ (σ := σ) (σ' := τ)] }
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem F ⟨es x, by
    change e (f (es.symm (es x))) = e (f x)
    rw [es.symm_apply_apply]⟩

theorem simpleTypeHomSpan_map_semilinear {σ τ : R →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗ[σ] X) (S : Submodule R X) :
    (simpleTypeHomSpan R X S).map e.toLinearMap =
      simpleTypeHomSpan R X (S.map e.toLinearMap) := by
  refine le_antisymm (simpleTypeHomSpan_map_semilinear_le e S) ?_
  have hinv : (S.map e.toLinearMap).map e.symm.toLinearMap = S :=
    (Submodule.map_symm_eq_iff e).mpr rfl
  have h := simpleTypeHomSpan_map_semilinear_le e.symm (S.map e.toLinearMap)
  rw [hinv] at h
  intro x hx
  exact ⟨e.symm x, h ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩

/-- The canonical Hom span depends only on the actual isomorphism
type of the source module. -/
theorem simpleTypeHomSpan_eq_of_source_equiv
    {W W' : Type*} [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module R W'] (e : W ≃ₗ[R] W') :
    simpleTypeHomSpan R X W = simpleTypeHomSpan R X W' := by
  unfold simpleTypeHomSpan
  apply le_antisymm
  · refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem (f.comp e.symm.toLinearMap)
      ⟨e x, by simp⟩
  · refine iSup_le fun f => ?_
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem (f.comp e.toLinearMap)
      ⟨e.symm x, by simp⟩

/-- The semilinear translate of a simple submodule is simple for the
same acting ring. -/
theorem simple_semilinear_image {σ τ : R →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃ₛₗ[σ] X) (S : Submodule R X) [IsSimpleModule R S] :
    IsSimpleModule R (S.map e.toLinearMap) :=
  ((e.submoduleMap S).toLinearMap.isSimpleModule_iff_of_bijective
    (e.submoduleMap S).bijective).mp inferInstance

#print axioms simpleTypeHomSpan_map_semilinear
#print axioms simpleTypeHomSpan_eq_of_source_equiv
#print axioms simple_semilinear_image

end LiftingCharZero.CHT
