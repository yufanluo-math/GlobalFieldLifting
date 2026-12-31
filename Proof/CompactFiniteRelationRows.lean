module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section


/-! Reducing the rows of all closed generator relations to a finite
subfamily that works after every change of scalars. -/

noncomputable section

namespace LiftingAudit

open scoped BigOperators

section FiniteRows

variable {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D] [IsNoetherian R D]

theorem exists_finset_spanning_relation_rows (rows : Set D) :
    ∃ S : Finset D, (S : Set D) ⊆ rows ∧ Submodule.span R rows = Submodule.span R (S : Set D) :=
  (Submodule.fg_span_iff_fg_span_finset_subset rows).mp (isNoetherian_def.mp inferInstance _)

end FiniteRows

variable {R S I : Type*} [CommRing R] [CommRing S] [Algebra R S] [Fintype I]

def relationRowEvaluation (x : I → S) : (I → R) →ₗ[R] S where
  toFun a := ∑ i, (algebraMap R S) (a i) * x i
  map_add' a b := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def, Finset.mul_sum,
      RingHom.id_apply]

theorem relationRowEvaluation_zero_iff (rows : Set (I → R)) (finiteRows : Finset (I → R))
    (hsub : (finiteRows : Set (I → R)) ⊆ rows)
    (hspan : Submodule.span R rows = Submodule.span R (finiteRows : Set (I → R))) (x : I → S) :
    (∀ a ∈ rows, relationRowEvaluation x a = 0) ↔
      ∀ a ∈ finiteRows, relationRowEvaluation x a = 0 := by
  refine ⟨fun h a ha => h a (hsub ha), fun h a ha => ?_⟩
  have hk : Submodule.span R (finiteRows : Set (I → R)) ≤ LinearMap.ker (relationRowEvaluation x) :=
    Submodule.span_le.mpr h
  have ha' : a ∈ Submodule.span R (finiteRows : Set (I → R)) := hspan ▸ Submodule.subset_span ha
  exact hk ha'

theorem exists_finite_relation_rows_uniform_in_scalars [IsNoetherianRing R] (rows : Set (I → R)) :
    ∃ finiteRows : Finset (I → R), (finiteRows : Set (I → R)) ⊆ rows ∧
      ∀ (x : I → S), (∀ a ∈ rows, relationRowEvaluation x a = 0) ↔
        ∀ a ∈ finiteRows, relationRowEvaluation x a = 0 := by
  obtain ⟨finiteRows, hsub, hspan⟩ := exists_finset_spanning_relation_rows (R := R) rows
  exact ⟨finiteRows, hsub, relationRowEvaluation_zero_iff rows finiteRows hsub hspan⟩

#print axioms exists_finset_spanning_relation_rows
#print axioms exists_finite_relation_rows_uniform_in_scalars

end LiftingAudit
