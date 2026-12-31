module

public import RootCongruenceGroups

@[expose] public section


noncomputable section

namespace LiftingAudit.RootPivotSteps

open Matrix IsLocalRing RootCongruenceGroups

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

local notation "SL" => SpecialLinearGroup n R

/-- Previously processed rows and columns are diagonal. -/
def diagonalOn (S : Finset n) (A : SL) : Prop :=
  ∀ i j, i ≠ j → (i ∈ S ∨ j ∈ S) → A.val i j = 0

theorem left_preserves (S : Finset n) {A : SL} (hA : diagonalOn S A)
    {i p : n} (hip : i ≠ p) (hi : i ∉ S) (hp : p ∉ S) (c : R) :
    diagonalOn S (SpecialLinearGroup.transvection hip c * A) := by
  intro a b hab hS
  change (transvection i p c * A.val) a b = 0
  by_cases h : a = i
  · subst a
    have hb : b ∈ S := hS.resolve_left hi
    have hpb : p ≠ b := fun e => hp (e.symm ▸ hb)
    rw [transvection_mul_apply_same, hA i b hab (Or.inr hb), hA p b hpb (Or.inr hb),
      mul_zero, add_zero]
  · rw [transvection_mul_apply_of_ne _ _ _ _ h]
    exact hA a b hab hS

theorem right_preserves (S : Finset n) {A : SL} (hA : diagonalOn S A)
    {p j : n} (hpj : p ≠ j) (hp : p ∉ S) (hj : j ∉ S) (c : R) :
    diagonalOn S (A * SpecialLinearGroup.transvection hpj c) := by
  intro a b hab hS
  change (A.val * transvection p j c) a b = 0
  by_cases h : b = j
  · subst b
    have hₐ : a ∈ S := hS.resolve_right hj
    have hap : a ≠ p := fun e => hp (e ▸ hₐ)
    rw [mul_transvection_apply_same, hA a j hab (Or.inl hₐ), hA a p hap (Or.inl hₐ),
      mul_zero, add_zero]
  · rw [mul_transvection_apply_of_ne _ _ _ _ h]
    exact hA a b hab hS

theorem offdiag_mem (I : Ideal R) {A : SL} (hA : A ∈ principalCongruence I)
    {i j : n} (hij : i ≠ j) : A.val i j ∈ I := by
  have h := (mem_principalCongruence_iff I A).mp hA i j
  rwa [Matrix.one_apply_ne hij, sub_zero] at h

variable [IsLocalRing R]

/-- One column elimination uses an actual root coefficient in the
    congruence ideal of the pivoted matrix. -/
theorem left_pivot (I : Ideal R) (hI : I ≤ maximalIdeal R) {A : SL}
    (hA : A ∈ principalCongruence I) {i p : n} (hip : i ≠ p) :
    ∃ c ∈ I, (SpecialLinearGroup.transvection hip c * A).val i p = 0 := by
  obtain ⟨d, hd⟩ := diagUnit_of_mem_principalCongruence I hI hA p
  let c := -(A.val i p) * (d⁻¹ : Rˣ).val
  refine ⟨c, I.mul_mem_right _ (I.neg_mem (offdiag_mem I hA hip)), ?_⟩
  change (transvection i p c * A.val) i p = 0
  rw [transvection_mul_apply_same]
  change A.val i p + ((-A.val i p) * (d⁻¹ : Rˣ).val) * A.val p p = 0
  rw [← hd, mul_assoc, d.inv_mul, mul_one, add_neg_cancel]

/-- One row elimination uses an actual root coefficient in the same
    ideal, acting from the right. -/
theorem right_pivot (I : Ideal R) (hI : I ≤ maximalIdeal R) {A : SL}
    (hA : A ∈ principalCongruence I) {p j : n} (hpj : p ≠ j) :
    ∃ c ∈ I, (A * SpecialLinearGroup.transvection hpj c).val p j = 0 := by
  obtain ⟨d, hd⟩ := diagUnit_of_mem_principalCongruence I hI hA p
  let c := -(A.val p j) * (d⁻¹ : Rˣ).val
  refine ⟨c, I.mul_mem_right _ (I.neg_mem (offdiag_mem I hA hpj)), ?_⟩
  change (A.val * transvection p j c) p j = 0
  rw [mul_transvection_apply_same]
  change A.val p j + ((-A.val p j) * (d⁻¹ : Rˣ).val) * A.val p p = 0
  rw [← hd, mul_assoc, d.inv_mul, mul_one, add_neg_cancel]

#print axioms left_pivot
#print axioms right_pivot
#print axioms left_preserves
#print axioms right_preserves

end LiftingAudit.RootPivotSteps
