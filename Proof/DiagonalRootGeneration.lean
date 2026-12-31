module

public import DepthControlledDiagonalPair
public import RootCongruenceGroups

@[expose] public section


noncomputable section

namespace LiftingAudit.DiagonalRootGeneration

open Matrix IsLocalRing DepthControlledDiagonalPair RootCongruenceGroups

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

local notation "SL" => SpecialLinearGroup n R

def pairSL {i j : n} (hij : i ≠ j) (d : Rˣ) : SL :=
  ⟨pairDiagonal i j d, by
    have hd : (d : R) = 1 + ((d : R) - 1)*1 := by ring
    rw [pairDiagonal_four_transvections hij d ((d : R) - 1) 1 hd]
    simp [Matrix.det_mul, hij, hij.symm]⟩

theorem inverse_sub_one_mem (I : Ideal R) (d : Rˣ) (hd : (d : R) - 1 ∈ I) :
    (d⁻¹ : Rˣ).val - 1 ∈ I := by
  have h : (d⁻¹ : Rˣ).val - 1 = -((d : R)-1) * (d⁻¹ : Rˣ).val := by
    rw [neg_mul, sub_mul, one_mul, d.mul_inv, neg_sub]
  rw [h]
  exact I.mul_mem_right _ (I.neg_mem hd)

theorem pairSL_congruent (I : Ideal R) {i j : n} (hij : i ≠ j) (d : Rˣ)
    (hd : (d : R) - 1 ∈ I) : pairSL hij d ∈ principalCongruence I := by
  apply (mem_principalCongruence_iff I _).mpr
  intro a b
  change pairDiagonal i j d a b - (1 : Matrix n n R) a b ∈ I
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · simpa only [pairDiagonal, diagonal_apply_eq, hai, if_true, Matrix.one_apply_eq] using hd
    · by_cases haj : a = j
      · subst a
        rw [pairDiagonal, diagonal_apply_eq, if_neg hij.symm, if_pos rfl, Matrix.one_apply_eq]
        exact inverse_sub_one_mem I d hd
      · simp only [pairDiagonal, diagonal_apply_eq, hai, haj, if_false, Matrix.one_apply_eq, sub_self]
        exact I.zero_mem
  · simp only [pairDiagonal, diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, sub_zero]
    exact I.zero_mem

theorem pairSL_root (π : R) (a : ℕ) {i j : n} (hij : i ≠ j) (d : Rˣ)
    (hd : (d : R) - 1 ∈ Ideal.span {π^(a+a)}) : pairSL hij d ∈ rootGroup (Ideal.span {π^a}) := by
  obtain ⟨x, y, hx, hy, hxi, hyi, hw⟩ := pairDiagonal_at_depths hij d π a a hd
  let E : Subgroup SL := rootGroup (Ideal.span {π^a})
  have he : pairSL hij d =
      SpecialLinearGroup.transvection hij.symm (-(y*(d⁻¹ : Rˣ).val)) *
        SpecialLinearGroup.transvection hij x * SpecialLinearGroup.transvection hij.symm y *
          SpecialLinearGroup.transvection hij (-(x*(d⁻¹ : Rˣ).val)) := Subtype.ext hw
  rw [he]
  exact E.mul_mem (E.mul_mem (E.mul_mem (root_mem _ hij.symm hyi) (root_mem _ hij hx))
    (root_mem _ hij.symm hy)) (root_mem _ hij hxi)

private theorem pairSL_mul_apply {i j : n} (hij : i ≠ j) (d : Rˣ) (A : SL) (r s : n) :
    (pairSL hij d * A).val r s =
      (if r = i then (d : R) else if r = j then (d⁻¹ : Rˣ).val else 1) * A.val r s := by
  change (pairDiagonal i j d * A.val) r s = _
  exact Matrix.diagonal_mul _ _ _ _

variable [IsLocalRing R]

private theorem normalizeAux (π : R) (a : ℕ)
    (hI : Ideal.span {π^(a+a)} ≤ maximalIdeal R) (pivot : n)
    (A : SL) (hA : A ∈ principalCongruence (Ideal.span {π^(a+a)}))
    (hdiag : ∀ i j, i ≠ j → A.val i j = 0)
    (S : Finset n) (hS : ∀ i ∈ S, i ≠ pivot) :
    ∃ L ∈ rootGroup (Ideal.span {π^a}), L ∈ principalCongruence (Ideal.span {π^(a+a)}) ∧
      (∀ i ∈ S, (L*A).val i i = 1) ∧ (∀ i j, i ≠ j → (L*A).val i j = 0) := by
  let I := Ideal.span ({π^(a+a)} : Set R)
  let E := rootGroup (n := n) (Ideal.span ({π^a} : Set R))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, E.one_mem, (principalCongruence I).one_mem, by simp, by simpa using hdiag⟩
  | @insert i S hi ih =>
    obtain ⟨L, hLE, hLI, hLS, hLd⟩ := ih (fun j hj => hS j (Finset.mem_insert_of_mem hj))
    let B := L*A
    have hBi : B ∈ principalCongruence I := (principalCongruence I).mul_mem hLI hA
    obtain ⟨d, hd⟩ := diagUnit_of_mem_principalCongruence I hI hBi i
    have hdI : (d : R)-1 ∈ I := by
      rw [hd]
      simpa only [Matrix.one_apply_eq] using (mem_principalCongruence_iff I B).mp hBi i i
    have hip := hS i (Finset.mem_insert_self i S)
    let P := pairSL hip d⁻¹
    have hPdepth : (d⁻¹ : Rˣ).val - 1 ∈ I := inverse_sub_one_mem I d hdI
    refine ⟨P*L, E.mul_mem (pairSL_root π a hip d⁻¹ hPdepth) hLE,
      (principalCongruence I).mul_mem (pairSL_congruent I hip d⁻¹ hPdepth) hLI, ?_, ?_⟩
    · intro j hj
      rw [mul_assoc]
      change (pairSL hip d⁻¹ * B).val j j = 1
      rw [pairSL_mul_apply]
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · rw [if_pos rfl, ← hd, d.inv_mul]
      · have hji : j ≠ i := fun e => hi (e ▸ hjS)
        simp only [if_neg hji, if_neg (hS j (Finset.mem_insert_of_mem hjS)), one_mul]
        exact hLS j hjS
    · intro j k hjk
      rw [mul_assoc]
      change (pairSL hip d⁻¹ * B).val j k = 0
      rw [pairSL_mul_apply, hLd j k hjk, mul_zero]

/-- A determinant-one diagonal matrix at doubled depth is in the
    root subgroup at the original depth, in arbitrary finite rank. -/
theorem diagonal_mem_rootGroup (π : R) (a : ℕ)
    (hI : Ideal.span {π^(a+a)} ≤ maximalIdeal R) (A : SL)
    (hA : A ∈ principalCongruence (Ideal.span {π^(a+a)}))
    (hdiag : ∀ i j, i ≠ j → A.val i j = 0) : A ∈ rootGroup (Ideal.span {π^a}) := by
  classical
  cases isEmpty_or_nonempty n with
  | inl he =>
    have h : A = 1 := Subtype.ext (Matrix.ext fun i _ => (he.false i).elim)
    rw [h]
    exact (rootGroup _).one_mem
  | inr hn =>
    let pivot := Classical.choice hn
    let S := (Finset.univ : Finset n).erase pivot
    obtain ⟨L, hL, _, hLS, hLd⟩ := normalizeAux π a hI pivot A hA hdiag S
      (fun i hi => (Finset.mem_erase.mp hi).1)
    let B := L*A
    have hf (i : n) (hi : i ≠ pivot) : B.val i i = 1 :=
      hLS i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    have hd : B.val = Matrix.diagonal fun i => B.val i i := by
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ hij, hLd i j hij]
    have hPivot : B.val pivot pivot = 1 := by
      have hdet := B.det_coe
      rw [hd, Matrix.det_diagonal, Fintype.prod_eq_single pivot (fun i hi => hf i hi)] at hdet
      exact hdet
    have hB : B = 1 := by
      apply Subtype.ext
      change B.val = (1 : Matrix n n R)
      rw [hd]
      ext i j
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        by_cases hi : i = pivot
        · rwa [hi]
        · exact hf i hi
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hAB : A = L⁻¹ := by
      have he := congrArg (fun C : SL => L⁻¹*C) hB
      simpa only [B, ← mul_assoc, inv_mul_cancel, one_mul, mul_one] using he
    rw [hAB]
    exact (rootGroup _).inv_mem hL

#print axioms pairSL_root
#print axioms diagonal_mem_rootGroup

end LiftingAudit.DiagonalRootGeneration
