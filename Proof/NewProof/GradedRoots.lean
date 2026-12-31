module

public import NewProof.GradedMarks
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Explicit choices of the marked square-zero generators. The rank tests
and trace projection adapt the earlier TraceZeroRootAdditiveSpan433.lean
to exactly the two families in the current manuscript. -/
noncomputable section
namespace NewProof.Graded
open Matrix
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι k

def tilted (i j : ι) (a : k) : Mat :=
  vecMulVec (Pi.single i a - Pi.single j a) (Pi.single i 1 + Pi.single j 1)

def roots (ι k : Type*) [Field k] [DecidableEq ι] : Set (Matrix ι ι k) :=
  {A | ∃ (i j : ι) (a : k), i ≠ j ∧ a ≠ 0 ∧ (A = single i j a ∨ A = tilted i j a)}

omit [DecidableEq ι] in
private theorem rank_pos_of_entry {A : Mat} {i j : ι} (h : A i j ≠ 0) : 1 ≤ A.rank := by
  let B := A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hB : B.det ≠ 0 := by simpa only [B, Matrix.det_fin_one, Matrix.submatrix_apply] using h
  have hr : B.rank = 1 := by simpa using Matrix.rank_of_det_ne_zero hB
  rw [← hr]
  exact Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)

omit [Fintype ι] in
private theorem single_as_vecMulVec (i j : ι) (a : k) :
    (single i j a : Mat) = vecMulVec (Pi.single i a) (Pi.single j 1) := by
  ext s t
  by_cases hs : i = s <;> by_cases ht : j = t <;>
    simp [Matrix.vecMulVec_apply, Matrix.single, hs, ht, eq_comm]

omit [Fintype ι] in
theorem tilted_expand (i j : ι) (a : k) :
    tilted i j a = (single i i a + single i j a) - (single j i a + single j j a) := by
  simp only [tilted, sub_vecMulVec, vecMulVec_add, ← single_as_vecMulVec]
  abel

theorem roots_good {A : Mat} (hA : A ∈ roots ι k) :
    A.trace = 0 ∧ A.rank = 1 ∧ A*A = 0 := by
  obtain ⟨i,j,a,hij,ha,rfl|rfl⟩ := hA
  · refine ⟨trace_single_eq_of_ne _ _ _ hij,?_,single_mul_single_of_ne _ _ _ _ hij.symm _⟩
    apply le_antisymm
    · rw [single_as_vecMulVec]
      exact Matrix.rank_vecMulVec_le _ _
    · apply rank_pos_of_entry (i:=i) (j:=j)
      simpa using ha
  · let w : ι → k := Pi.single i a - Pi.single j a
    let v : ι → k := Pi.single i 1 + Pi.single j 1
    have hdot : v ⬝ᵥ w = 0 := by simp [v,w,dotProduct_sub,hij,hij.symm]
    change (vecMulVec w v).trace = 0 ∧ (vecMulVec w v).rank = 1 ∧
      vecMulVec w v * vecMulVec w v = 0
    refine ⟨?_,le_antisymm (rank_vecMulVec_le w v) ?_,?_⟩
    · rw [trace_vecMulVec,dotProduct_comm,hdot]
    · apply rank_pos_of_entry (i:=i) (j:=i)
      simpa [w,v,vecMulVec_apply,hij,hij.symm] using ha
    · rw [vecMulVec_mul_vecMulVec,hdot,zero_smul]
      ext s t; simp [vecMulVec_apply]

variable (p : ℕ) [Module (ZMod p) k]
local notation "W" => Submodule.span (ZMod p) (roots ι k)

omit [Fintype ι] in
theorem single_mem_root_span {i j : ι} (hij : i ≠ j) (a : k) : single i j a ∈ W := by
  by_cases ha : a = 0
  · rw [ha, single_zero]; exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨i,j,a,hij,ha,Or.inl rfl⟩

omit [Fintype ι] in
theorem diff_mem_root_span (i j : ι) (a : k) : single i i a - single j j a ∈ W := by
  by_cases hij : i = j
  · rw [hij,sub_self]; exact Submodule.zero_mem _
  by_cases ha : a = 0
  · rw [ha,single_zero,single_zero,sub_self]; exact Submodule.zero_mem _
  have h : tilted i j a ∈ W := Submodule.subset_span ⟨i,j,a,hij,ha,Or.inr rfl⟩
  have he := Submodule.add_mem _ (Submodule.sub_mem _ h (single_mem_root_span p hij a))
    (single_mem_root_span p (Ne.symm hij) a)
  rw [tilted_expand] at he
  convert he using 1
  abel

theorem roots_span (i₀ : ι) (X : Mat) (hX : X.trace = 0) : X ∈ W := by
  have h (Y : Mat) : Y - single i₀ i₀ Y.trace ∈ W := by
    induction Y using Matrix.induction_on' with
    | h_zero =>
      rw [trace_zero,single_zero,sub_zero]
      exact Submodule.zero_mem _
    | h_add B C hb hc =>
      rw [trace_add,single_add,add_sub_add_comm]
      exact Submodule.add_mem _ hb hc
    | h_std_basis i j a =>
      by_cases hij : i = j
      · subst j
        rw [trace_single_eq_same]; exact diff_mem_root_span p _ _ _
      · rw [trace_single_eq_of_ne _ _ _ hij,single_zero,sub_zero]
        exact single_mem_root_span p hij a
  simpa only [hX,single_zero,sub_zero] using h X

end NewProof.Graded
