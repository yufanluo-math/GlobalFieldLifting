module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

@[expose] public section


/-!
The tame Jordan centralizer calculation in Proposition 3.1.

A length `j + 1` block is indexed by a degree `a < j + 1`
and a copy of that block. An entry of the coefficient array is the
coefficient of `t^d` in the image of the generator of the source copy.
The annihilator of this image forces the explicit vanishing in
`generatorMatrix`.
-/

namespace TameJordanCentralizerDet

open scoped BigOperators
open Matrix

abbrev Degree (n : ℕ) := Σ j : Fin n, Fin (j.val + 1)
abbrev Index {n : ℕ} (m : Fin n → ℕ) := Σ a : Degree n, Fin (m a.1)

variable {n : ℕ} {m : Fin n → ℕ} {R : Type*} [CommRing R]

private def weight (a : Degree n) : ℤ := (a.1.val : ℤ) - 2 * a.2.val

private def orderedDegree (a : Degree n) : ℤ ×ₗ ℕ :=
  toLex (weight a, a.1.val)

private theorem orderedDegree_injective : Function.Injective (orderedDegree (n := n)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hprod := toLex.injective h
  have hi : i = j := Fin.ext (congrArg Prod.snd hprod)
  subst j
  have ha : a = b := Fin.ext (by
    have hh := congrArg Prod.fst hprod
    change (i.val : ℤ) - 2 * a.val = (i.val : ℤ) - 2 * b.val at hh
    omega)
  subst b
  rfl

noncomputable local instance : LinearOrder (Degree n) :=
  LinearOrder.lift' orderedDegree orderedDegree_injective

/-- The matrices of maps of truncated Jordan modules, in monomial bases. -/
def generatorMatrix
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R) :
    Matrix (Index m) (Index m) R :=
  fun i j =>
    if j.1.2.val ≤ i.1.2.val ∧ i.1.1.val ≤ j.1.1.val + (i.1.2.val - j.1.2.val) then
      c i.1.1 j.1.1 i.2 j.2 (i.1.2.val - j.1.2.val)
    else 0

/-- The reversed weight orders the monomials so the centralizer matrix
is block upper triangular. Equal weights for unequal lengths have zero
entries, so breaking those ties by length does not change the calculation. -/
theorem generatorMatrix_blockTriangular
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R) :
    (generatorMatrix c).BlockTriangular Sigma.fst := by
  rintro ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,v⟩ h
  change orderedDegree ⟨j,b⟩ < orderedDegree ⟨i,a⟩ at h
  rw [orderedDegree, orderedDegree, Prod.Lex.toLex_lt_toLex] at h
  change (j.val : ℤ) - 2*b.val < (i.val : ℤ) - 2*a.val ∨
    (j.val : ℤ) - 2*b.val = (i.val : ℤ) - 2*a.val ∧ j.val < i.val at h
  change (if b.val ≤ a.val ∧ i.val ≤ j.val + (a.val - b.val)
    then c i j u v (a.val - b.val) else 0) = 0
  rw [if_neg]
  omega

private def degreeFiber (a : Degree n) :
    Fin (m a.1) ≃ { i : Index m // i.1 = a } where
  toFun i := ⟨⟨a, i⟩, rfl⟩
  invFun i := i.2 ▸ i.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨i,x⟩,rfl⟩; rfl

/-- The determinant is the product of the equal-length constant-block
determinants, with each factor repeated once per degree of that length. -/
theorem generatorMatrix_det
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R) :
    (generatorMatrix c).det =
      ∏ j : Fin n, (Matrix.of fun u v : Fin (m j) => c j j u v 0).det ^ (j.val + 1) := by
  classical
  have hBlock (a : Degree n) :
      ((generatorMatrix c).toSquareBlock Sigma.fst a).det =
        (Matrix.of fun u v : Fin (m a.1) => c a.1 a.1 u v 0).det := by
    rw [← Matrix.det_submatrix_equiv_self (degreeFiber a)]
    congr 1
    ext u v
    change (if a.2.val ≤ a.2.val ∧ a.1.val ≤ a.1.val + (a.2.val - a.2.val)
      then c a.1 a.1 u v (a.2.val - a.2.val) else 0) = c a.1 a.1 u v 0
    simp
  rw [(generatorMatrix_blockTriangular c).det_fintype]
  simp_rw [hBlock]
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  change (∏ _ : Fin (j.val + 1), (Matrix.of fun u v : Fin (m j) => c j j u v 0).det) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem generatorMatrix_strict
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R)
    (hzero : ∀ j u v, c j j u v 0 = 0) :
    ∀ i j : Index m, weight j.1 ≤ weight i.1 → generatorMatrix c i j = 0 := by
  rintro ⟨⟨i,a⟩,u⟩ ⟨⟨j,b⟩,v⟩ h
  change (j.val : ℤ) - 2*b.val ≤ (i.val : ℤ) - 2*a.val at h
  change (if b.val ≤ a.val ∧ i.val ≤ j.val + (a.val - b.val)
    then c i j u v (a.val - b.val) else 0) = 0
  split
  · next hab =>
    have hij : i = j := Fin.ext (by omega)
    subst j
    rw [show a.val - b.val = 0 by omega]
    exact hzero i u v
  · rfl

private theorem strictMatrix_pow_zero_entry {C : Matrix (Index m) (Index m) R}
    (hC : ∀ i j, weight j.1 ≤ weight i.1 → C i j = 0) (k : ℕ) :
    ∀ i j : Index m, weight j.1 < weight i.1 + k → (C ^ k) i j = 0 := by
  classical
  induction k with
  | zero =>
    intro i j h
    have hij : i ≠ j := by
      rintro rfl
      simp at h
    rw [pow_zero, Matrix.one_apply_ne hij]
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hlj : weight j.1 ≤ weight l.1
    · rw [hC l j hlj, mul_zero]
    · rw [ih i l (by omega), zero_mul]

/-- A map with zero equal-length constant blocks is nilpotent. The bound
is uniform in the multiplicities of the blocks. -/
theorem generatorMatrix_pow_eq_zero
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R)
    (hzero : ∀ j u v, c j j u v 0 = 0) :
    generatorMatrix c ^ (2 * n) = 0 := by
  ext i j
  change (generatorMatrix c ^ (2*n)) i j = 0
  apply strictMatrix_pow_zero_entry (generatorMatrix_strict c hzero)
  have hi := i.1.1.isLt
  have hi' := i.1.2.isLt
  have hj := j.1.1.isLt
  change (j.1.1.val : ℤ) - 2*j.1.2.val <
    (i.1.1.val : ℤ) - 2*i.1.2.val + ↑(2*n)
  omega

private theorem strictMatrix_prod_zero_entry
    (l : List (Matrix (Index m) (Index m) R))
    (hl : ∀ C ∈ l, ∀ i j, weight j.1 ≤ weight i.1 → C i j = 0) :
    ∀ i j : Index m, weight j.1 < weight i.1 + l.length → l.prod i j = 0 := by
  classical
  induction l with
  | nil =>
    intro i j h
    have hij : i ≠ j := by
      rintro rfl
      simp at h
    rw [List.prod_nil, Matrix.one_apply_ne hij]
  | cons C l ih =>
    intro i j h
    rw [List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : weight k.1 ≤ weight i.1
    · rw [hl C List.mem_cons_self i k hki, zero_mul]
    · rw [ih (fun E hE => hl E (List.mem_cons_of_mem _ hE)) k j (by
        simp only [List.length_cons] at h
        omega), mul_zero]

/-- Any sufficiently long product of matrices with zero constant blocks
vanishes, even when the matrices have different coefficients. -/
theorem generatorMatrix_list_prod_eq_zero
    (l : List (∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R))
    (hlen : 2 * n ≤ l.length)
    (hzero : ∀ c ∈ l, ∀ j u v, c j j u v 0 = 0) :
    (l.map generatorMatrix).prod = 0 := by
  ext i j
  change (l.map generatorMatrix).prod i j = 0
  apply strictMatrix_prod_zero_entry
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    exact generatorMatrix_strict c (hzero c hc)
  · rw [List.length_map]
    have hi := i.1.1.isLt
    have hi' := i.1.2.isLt
    have hj := j.1.1.isLt
    change (j.1.1.val : ℤ) - 2*j.1.2.val <
      (i.1.1.val : ℤ) - 2*i.1.2.val + ↑l.length
    omega

/-- The equal-length coefficient at degree zero. -/
def constantBlock (M : Matrix (Index m) (Index m) R) (j : Fin n) :
    Matrix (Fin (m j)) (Fin (m j)) R :=
  fun u v => M ⟨⟨j, 0⟩, u⟩ ⟨⟨j, 0⟩, v⟩

/-- The equal-length constant-block extraction respects multiplication for
the tame centralizer matrices. -/
theorem constantBlock_mul
    (c d : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R) (j : Fin n) :
    constantBlock (generatorMatrix c * generatorMatrix d) j =
      constantBlock (generatorMatrix c) j * constantBlock (generatorMatrix d) j := by
  classical
  ext u v
  simp only [constantBlock, Matrix.mul_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single (⟨j, 0⟩ : Degree n)]
  · rintro ⟨l,a⟩ _ h
    apply Finset.sum_eq_zero
    intro x _
    change (if a.val ≤ 0 ∧ j.val ≤ l.val + (0 - a.val) then
        c j l u x (0 - a.val) else 0) *
      (if 0 ≤ a.val ∧ l.val ≤ j.val + (a.val - 0) then
        d l j x v (a.val - 0) else 0) = 0
    by_cases hc : a.val ≤ 0 ∧ j.val ≤ l.val + (0 - a.val)
    · rw [if_pos hc, if_neg, mul_zero]
      intro hd
      have hlj : l = j := Fin.ext (by omega)
      subst l
      have ha : a = 0 := Fin.ext (Nat.eq_zero_of_le_zero hc.1)
      subst a
      exact h rfl
    · rw [if_neg hc, zero_mul]
  · simp

#print axioms generatorMatrix_blockTriangular
#print axioms generatorMatrix_det
#print axioms generatorMatrix_pow_eq_zero
#print axioms generatorMatrix_list_prod_eq_zero
#print axioms constantBlock_mul

end TameJordanCentralizerDet
