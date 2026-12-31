module

public import PrimePowerSimpleAdjoin433
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [ExpChar L p]

/-- Adding a new exponent-one generator to an intermediate field multiplies
its degree over the base by the prime `p`. -/
theorem finrank_adjoin_insert_of_prime_pow433 (hp : p.Prime) (s : Set L)
    (x : L) (hx : x ∉ adjoin F s)
    (hpow : x ^ p ∈ Set.range (algebraMap F L)) :
    Module.finrank F (adjoin F (insert x s)) = Module.finrank F (adjoin F s) * p := by
  let K := adjoin F s
  let E := adjoin K ({x} : Set L)
  have hk : x ∉ Set.range (algebraMap K L) := by
    rintro ⟨z, rfl⟩
    exact hx z.property
  obtain ⟨a, ha⟩ := hpow
  have hpow' : x ^ p = algebraMap K L (algebraMap F K a) := by
    rw [← IsScalarTower.algebraMap_apply F K L]
    exact ha.symm
  have hdeg : Module.finrank K E = p :=
    finrank_simple_adjoin_of_prime_pow433 hp x hk (algebraMap F K a) hpow'
  have hadd : E.restrictScalars F = adjoin F (insert x s) := by
    simpa only [Set.union_singleton] using adjoin_adjoin_left F (S := s) ({x} : Set L)
  rw [← hadd]
  change Module.finrank F E = Module.finrank F K * p
  rw [← Module.finrank_mul_finrank F K E, hdeg]

private theorem image_finset_insert433 {ι V : Type*} [DecidableEq ι]
    (a : ι → V) (i : ι) (s : Finset ι) :
    a '' ((insert i s : Finset ι) : Set ι) = insert (a i) (a '' (s : Set ι)) := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, (rfl | hj), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Or.inl rfl, rfl⟩
    · exact ⟨j, Or.inr hj, rfl⟩

/-- Keep a subfamily of the original generators by retaining a coordinate
exactly when it enlarges the current field. The final field is unchanged and
its degree records the number of retained coordinates. -/
theorem exists_subfamily_adjoin_degree_prime_pow433 (hp : p.Prime)
    {ι : Type*} [DecidableEq ι] (a : ι → L)
    (ha : ∀ i, a i ^ p ∈ Set.range (algebraMap F L)) (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧ adjoin F (a '' (t : Set ι)) = adjoin F (a '' (s : Set ι)) ∧
      Module.finrank F (adjoin F (a '' (t : Set ι))) = p ^ t.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.rfl, rfl, ?_⟩
    have hEmpty : a '' ((∅ : Finset ι) : Set ι) = (∅ : Set L) := by
      ext x
      simp
    rw [hEmpty, adjoin_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | @insert i s hi ih =>
    obtain ⟨t, hts, hgen, hdeg⟩ := ih
    by_cases hm : a i ∈ adjoin F (a '' (t : Set ι))
    · have hm' : a i ∈ adjoin F (a '' (s : Set ι)) := hgen ▸ hm
      refine ⟨t, hts.trans (Finset.subset_insert i s), hgen.trans ?_, hdeg⟩
      rw [image_finset_insert433]
      exact le_antisymm
        (adjoin.mono _ _ _ (Set.subset_insert _ _))
        (adjoin_le_iff.mpr (Set.insert_subset_iff.mpr ⟨hm', subset_adjoin _ _⟩))
    · have hit : i ∉ t := fun h => hi (hts h)
      refine ⟨insert i t, Finset.insert_subset_insert i hts, ?_, ?_⟩
      · simp only [image_finset_insert433]
        rw [← adjoin_insert_adjoin F (S := a '' (t : Set ι)),
          ← adjoin_insert_adjoin F (S := a '' (s : Set ι)), hgen]
      · rw [image_finset_insert433, finrank_adjoin_insert_of_prime_pow433 hp _ _ hm (ha i),
          hdeg, Finset.card_insert_of_notMem hit, pow_succ]

#print axioms finrank_adjoin_insert_of_prime_pow433
#print axioms exists_subfamily_adjoin_degree_prime_pow433

end LiftingCharZero.PadicFixedDeterminant
