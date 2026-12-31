module

public import RootPivotSteps

@[expose] public section


noncomputable section

namespace LiftingAudit.RootGaussElimination

open Matrix IsLocalRing RootCongruenceGroups RootPivotSteps

variable {R n : Type*} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]

local notation "SL" => SpecialLinearGroup n R

variable (I : Ideal R) (hI : I ≤ maximalIdeal R)
include hI

private theorem clearLeftAux (S : Finset n) (p : n) (hp : p ∉ S)
    (A : SL) (hA : A ∈ principalCongruence I) (hAS : diagonalOn S A)
    (T : Finset n) (hT : ∀ i ∈ T, i ≠ p ∧ i ∉ S) :
    ∃ L ∈ rootGroup I, diagonalOn S (L*A) ∧ ∀ i ∈ T, (L*A).val i p = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, (rootGroup I).one_mem, ?_, by simp⟩
    simpa only [one_mul] using hAS
  | @insert i T hi ih =>
    obtain ⟨L, hL, hLS, hLT⟩ := ih (fun j hj => hT j (Finset.mem_insert_of_mem hj))
    let B := L * A
    have hB : B ∈ principalCongruence I :=
      (principalCongruence I).mul_mem (rootGroup_le_principalCongruence I hL) hA
    obtain ⟨hip, hiS⟩ := hT i (Finset.mem_insert_self i T)
    obtain ⟨c, hc, hz⟩ := left_pivot I hI hB hip
    let E := SpecialLinearGroup.transvection hip c
    refine ⟨E*L, (rootGroup I).mul_mem (root_mem I hip hc) hL, ?_, ?_⟩
    · rw [mul_assoc]
      exact left_preserves S hLS hip hiS hp c
    · intro a ha
      rw [mul_assoc]
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hz
      · have hai : a ≠ i := fun e => hi (e ▸ ha)
        change (transvection i p c * B.val) a p = 0
        rw [transvection_mul_apply_of_ne _ _ _ _ hai]
        exact hLT a ha

private theorem clearRightAux (S : Finset n) (p : n) (hp : p ∉ S)
    (A : SL) (hA : A ∈ principalCongruence I) (hAS : diagonalOn S A)
    (T : Finset n) (hT : ∀ j ∈ T, p ≠ j ∧ j ∉ S) :
    ∃ Q ∈ rootGroup I, diagonalOn S (A*Q) ∧ (∀ j ∈ T, (A*Q).val p j = 0) ∧
      ∀ a, (A*Q).val a p = A.val a p := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, (rootGroup I).one_mem, ?_, by simp, by simp⟩
    simpa only [mul_one] using hAS
  | @insert j T hj ih =>
    obtain ⟨Q, hQ, hQS, hQT, hcol⟩ := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
    let B := A * Q
    have hB : B ∈ principalCongruence I :=
      (principalCongruence I).mul_mem hA (rootGroup_le_principalCongruence I hQ)
    obtain ⟨hpj, hjS⟩ := hT j (Finset.mem_insert_self j T)
    obtain ⟨c, hc, hz⟩ := right_pivot I hI hB hpj
    let E := SpecialLinearGroup.transvection hpj c
    refine ⟨Q*E, (rootGroup I).mul_mem hQ (root_mem I hpj hc), ?_, ?_, ?_⟩
    · rw [← mul_assoc]
      exact right_preserves S hQS hpj hp hjS c
    · intro b hb
      rw [← mul_assoc]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hz
      · have hbj : b ≠ j := fun e => hj (e ▸ hb)
        change (B.val * transvection p j c) p b = 0
        rw [mul_transvection_apply_of_ne _ _ _ _ hbj]
        exact hQT b hb
    · intro a
      rw [← mul_assoc]
      change (B.val * transvection p j c) a p = A.val a p
      rw [mul_transvection_apply_of_ne _ _ _ _ hpj]
      exact hcol a

/-- Clear the pivot row and column with root words at the original
    depth while preserving all previously cleared rows and columns. -/
theorem clearCross (S : Finset n) (p : n) (hp : p ∉ S)
    (A : SL) (hA : A ∈ principalCongruence I) (hAS : diagonalOn S A) :
    ∃ L ∈ rootGroup I, ∃ Q ∈ rootGroup I, diagonalOn (insert p S) (L*A*Q) := by
  classical
  let T := Finset.univ.filter (fun i => i ≠ p ∧ i ∉ S)
  have hT (i : n) (hi : i ∈ T) : i ≠ p ∧ i ∉ S := (Finset.mem_filter.mp hi).2
  obtain ⟨L, hL, hLS, hLT⟩ := clearLeftAux I hI S p hp A hA hAS T hT
  let B := L * A
  have hB : B ∈ principalCongruence I :=
    (principalCongruence I).mul_mem (rootGroup_le_principalCongruence I hL) hA
  obtain ⟨Q, hQ, hQS, hQT, hcol⟩ := clearRightAux I hI S p hp B hB hLS T
    (fun i hi => ⟨(hT i hi).1.symm, (hT i hi).2⟩)
  have hcolzero (i : n) (hi : i ≠ p) : (B*Q).val i p = 0 := by
    rw [hcol]
    by_cases hiS : i ∈ S
    · exact hLS i p hi (Or.inl hiS)
    · exact hLT i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hiS⟩)
  have hrowzero (j : n) (hj : p ≠ j) : (B*Q).val p j = 0 := by
    by_cases hjS : j ∈ S
    · exact hQS p j hj (Or.inr hjS)
    · exact hQT j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.symm, hjS⟩)
  refine ⟨L, hL, Q, hQ, fun i j hij hmem => ?_⟩
  rcases hmem with hi | hj
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hrowzero j hij
    · exact hQS i j hij (Or.inl hi)
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hcolzero i hij
    · exact hQS i j hij (Or.inr hj)

/-- Gauss elimination for determinant-one matrices near 1 over a
    local ring, with every elementary coefficient in the given ideal. -/
theorem diagonalize (A : SL) (hA : A ∈ principalCongruence I) :
    ∃ L ∈ rootGroup I, ∃ Q ∈ rootGroup I, ∀ i j, i ≠ j → (L*A*Q).val i j = 0 := by
  classical
  have h (S : Finset n) : ∃ L ∈ rootGroup I, ∃ Q ∈ rootGroup I, diagonalOn S (L*A*Q) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, (rootGroup I).one_mem, 1, (rootGroup I).one_mem, by simp [diagonalOn]⟩
    | @insert p S hp ih =>
      obtain ⟨L, hL, Q, hQ, hdiag⟩ := ih
      let B := L*A*Q
      have hB : B ∈ principalCongruence I :=
        (principalCongruence I).mul_mem
          ((principalCongruence I).mul_mem (rootGroup_le_principalCongruence I hL) hA)
          (rootGroup_le_principalCongruence I hQ)
      obtain ⟨E, hE, F, hF, hEF⟩ := clearCross I hI S p hp B hB hdiag
      refine ⟨E*L, (rootGroup I).mul_mem hE hL, Q*F, (rootGroup I).mul_mem hQ hF, ?_⟩
      simpa only [B, mul_assoc] using hEF
  obtain ⟨L, hL, Q, hQ, hdiag⟩ := h Finset.univ
  exact ⟨L, hL, Q, hQ, fun i j hij => hdiag i j hij (Or.inl (Finset.mem_univ _))⟩

#print axioms clearCross
#print axioms diagonalize

end LiftingAudit.RootGaussElimination
