module

public import NewProof.AuxTamePair

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Simultaneous splitting of trace and the auxiliary functional
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
local notation "M" => Matrix I I R

theorem pivot (h : i ≠ j) :
    ∃ l, l ≠ i ∧ (Fintype.card I ≠ 2 → l ≠ j) := by
  by_cases hc : Fintype.card I = 2
  · exact ⟨j,h.symm,fun hn => (hn hc).elim⟩
  by_contra! hn
  have he : Finset.univ = ({i,j} : Finset I) := by
    ext a
    by_cases ha : a = i
    · simp [ha]
    · have haj : a = j := (hn a ha).2
      simp [haj]
  exact hc (by rw [← Finset.card_univ,he,Finset.card_pair h])

theorem diag_small (h : i ≠ j) (hc : Fintype.card I = 2) {A : M}
    (ht : A.trace = 0) (ha : alpha i j A = 0) :
    ∀ a, A a a = 0 := by
  have he : Finset.univ = ({i,j} : Finset I) :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [Finset.card_univ,Finset.card_pair h,hc])).symm
  have hi : A i i = 0 := by simpa [alpha,hc] using ha
  have hj : A j j = 0 := by
    rw [Matrix.trace,he,Finset.sum_pair h] at ht
    simpa only [Matrix.diag_apply,hi,zero_add] using ht
  intro a
  have hm : a ∈ ({i,j} : Finset I) := he ▸ Finset.mem_univ a
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact hi
  · exact hj

theorem split_functionals (h : i ≠ j) :
    ∃ P Q : M, P.trace = 0 ∧ Q.trace = 1 ∧ alpha i j P = 1 ∧ alpha i j Q = 0 := by
  obtain ⟨l,hli,hlj⟩ := pivot h
  let E : M := single i i 1
  let Q : M := single l l 1
  have he : alpha i j E = 1 := by
    by_cases hc : Fintype.card I = 2
    · simp [alpha,E,hc]
    · simp [alpha,E,hc,single_apply_of_ne _ _ _ _ _ (show ¬(i = j ∧ i = j)
        from fun e => h e.1)]
  have hQ : alpha i j Q = 0 := by
    have hi : Q i i = 0 := single_apply_of_ne _ _ _ _ _ fun e => hli e.1
    by_cases hc : Fintype.card I = 2
    · simpa [alpha,hc] using hi
    · have hj : Q j j = 0 := single_apply_of_ne _ _ _ _ _ fun e => hlj hc e.1
      simp [alpha,hc,hi,hj]
  refine ⟨E-Q,Q,?_,trace_single_eq_same _ _,?_,hQ⟩
  · rw [trace_sub,show E.trace = 1 from trace_single_eq_same _ _,
      show Q.trace = 1 from trace_single_eq_same _ _,sub_self]
  · rw [map_sub,he,hQ,sub_zero]

def horizontal (i j : I) (P Q : M) : M →ₗ[R] M where
  toFun A := A - alpha i j A • P - A.trace • Q
  map_add' A B := by rw [map_add,trace_add,add_smul,add_smul]; abel
  map_smul' a A := by
    rw [RingHom.id_apply,map_smul,trace_smul,smul_sub,smul_sub,smul_smul,smul_smul]
    rfl

omit [DecidableEq I] in
theorem horizontal_mem {P Q : M} (hp : P.trace = 0) (hq : Q.trace = 1)
    (ap : alpha i j P = 1) (aq : alpha i j Q = 0) (A : M) :
    (horizontal i j P Q A).trace = 0 ∧ alpha i j (horizontal i j P Q A) = 0 := by
  change (A - alpha i j A • P - A.trace • Q).trace = 0 ∧
    alpha i j (A - alpha i j A • P - A.trace • Q) = 0
  simp [trace_sub,trace_smul,hp,hq,ap,aq]

#print axioms split_functionals
end NewProof.AuxTame
