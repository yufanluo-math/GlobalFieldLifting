module

public import Unconditional.EulerDiagonal

@[expose] public section


/-!
# Coordinates for moving subspaces

For V in a fixed finite-dimensional space Y, take a complement spanned
by a subset of a fixed basis of Y. Projecting the whole basis to V
gives generators yᵢ. On each of the at most 2^(dim Y) choices, changes
in the yᵢ belong to the fixed complement.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open Module Submodule
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {k K I : Type} [Field k] [AddCommGroup K] [Module k K]

theorem pivots (V : Submodule k K) (b : I → K) (s : Finset I) :
    ∃ t : Finset I, Disjoint V (span k (b '' (t : Set I))) ∧
      ∀ i ∈ s, b i ∈ V ⊔ span k (b '' (t : Set I)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨t,hd,hs⟩ := ih
    let T := span k (b '' (t : Set I))
    by_cases h : b i ∈ V ⊔ T
    · refine ⟨t,hd,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · exact h
      · exact hs j hm
    refine ⟨insert i t,?_,?_⟩
    · rw [Finset.coe_insert,Set.image_insert_eq,Submodule.disjoint_def]
      intro x hx he
      obtain ⟨a,y,hy,heq⟩ := mem_span_insert.mp he
      by_cases ha : a = 0
      · rw [ha,zero_smul,zero_add] at heq
        exact (Submodule.disjoint_def.mp hd) x hx (heq.symm ▸ hy)
      apply False.elim
      apply h
      have hxy : x-y ∈ V ⊔ T := (V ⊔ T).sub_mem
        ((show V ≤ V ⊔ T from le_sup_left) hx)
        ((show T ≤ V ⊔ T from le_sup_right) hy)
      have hm := (V ⊔ T).smul_mem a⁻¹ hxy
      rwa [heq,add_sub_cancel_right,inv_smul_smul₀ ha] at hm
    · rw [Finset.coe_insert,Set.image_insert_eq]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hm
      · exact (show span k (insert (b j) (b '' (t : Set I))) ≤ _ from le_sup_right)
          (subset_span (Set.mem_insert _ _))
      · exact (sup_le_sup_left (span_mono (Set.subset_insert _ _)) V) (hs j hm)

variable [Fintype I]

theorem projected_family (V : Submodule k K) (b : I → K) (h : V ≤ span k (Set.range b)) :
    ∃ (t : Finset I) (y : I → K),
      Disjoint V (span k (b '' (t : Set I))) ∧
      (∀ i, b i - y i ∈ span k (b '' (t : Set I))) ∧
      span k (Set.range y) = V := by
  obtain ⟨t,hd,ht⟩ := pivots V b Finset.univ
  let T := span k (b '' (t : Set I))
  have he (i : I) : ∃ y ∈ V, b i - y ∈ T := by
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp (ht i (Finset.mem_univ _))
    exact ⟨y,hy,by rw [← eq,add_sub_cancel_left]; exact hz⟩
  choose y hy hty using he
  refine ⟨t,y,hd,hty,?_⟩
  let W := span k (Set.range y)
  have hw : W ≤ V := by
    rw [show W = _ from rfl,Submodule.span_le]
    rintro _ ⟨i,rfl⟩; exact hy i
  refine le_antisymm hw ?_
  have hu : span k (Set.range b) ≤ W ⊔ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_sup.mpr
      ⟨y i,subset_span (Set.mem_range_self _),b i-y i,hty i,add_sub_cancel _ _⟩
  intro x hx
  obtain ⟨w,hw',z,hz,eq⟩ := Submodule.mem_sup.mp (hu (h hx))
  have hzv : z ∈ V := by
    rw [← eq] at hx
    simpa using V.sub_mem hx (hw hw')
  rw [Submodule.disjoint_def.mp hd z hzv hz,add_zero] at eq
  exact eq ▸ hw'

variable {Y : Submodule k K} [FiniteDimensional k Y]

def ambient (Y : Submodule k K) [FiniteDimensional k Y] :
    Fin (finrank k Y) → K := fun i => (finBasis k Y i).val

theorem ambient_span (Y : Submodule k K) [FiniteDimensional k Y] :
    span k (Set.range (ambient Y)) = Y := by
  have he : Set.range (ambient Y) = (Y.subtype '' Set.range (finBasis k Y)) := by
    exact Set.range_comp' Y.subtype (finBasis k Y)
  rw [he,← Submodule.map_span,Basis.span_eq,Submodule.map_top,Submodule.range_subtype]

def chart (Y : Submodule k K) [FiniteDimensional k Y] (t : Finset (Fin (finrank k Y))) :=
  span k (ambient Y '' (t : Set _))

theorem chart_le (t : Finset (Fin (finrank k Y))) : chart Y t ≤ Y := by
  rw [chart,Submodule.span_le]
  rintro _ ⟨i,_,rfl⟩; exact (finBasis k Y i).property

instance chart_fd (t : Finset (Fin (finrank k Y))) : FiniteDimensional k (chart Y t) :=
  Module.Finite.of_injective (Submodule.inclusion (chart_le t)) (Submodule.inclusion_injective _)

theorem chart_rank (t : Finset (Fin (finrank k Y))) : finrank k (chart Y t) ≤ finrank k Y :=
  Submodule.finrank_mono (chart_le t)

theorem fibre_count {A B : Type} [Finite A] [Finite B] (f : A → B) {n : ℕ}
    (h : ∀ b : B, Nat.card {a // f a = b} ≤ n) :
    Nat.card A ≤ Nat.card B * n := by
  classical
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,← Fintype.card_congr
    (Equiv.sigmaFiberEquiv f),Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : B, n := Finset.sum_le_sum (fun i _ => by
      simpa [Nat.card_eq_fintype_card] using h i)
    _ = _ := by simp

#print axioms projected_family
#print axioms fibre_count
end GlobalProof.FF.EulerGrowth
end
