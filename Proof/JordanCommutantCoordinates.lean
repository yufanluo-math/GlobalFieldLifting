module

public import TameJordanCentralizerDet

@[expose] public section


namespace TameJordanCentralizerDet

open Matrix
open scoped BigOperators

variable {n : ℕ} {m : Fin n → ℕ} {R : Type*} [CommRing R]

/-- Translation by \(k\) places in a Jordan block, truncated at its endpoint. -/
private def forward (k : ℕ) (i : Index m) : Option (Index m) :=
  if h : i.1.2.val + k < i.1.1.val + 1 then
    some ⟨⟨i.1.1, ⟨i.1.2.val + k, h⟩⟩, i.2⟩
  else none

private def backward (k : ℕ) (i : Index m) : Option (Index m) :=
  if _ : k ≤ i.1.2.val then
    some ⟨⟨i.1.1, ⟨i.1.2.val - k, lt_of_le_of_lt (Nat.sub_le _ _) i.1.2.isLt⟩⟩, i.2⟩
  else none

private theorem forward_eq_some_iff {k : ℕ} {i j : Index m} :
    forward k j = some i ↔ backward k i = some j := by
  constructor
  · intro h
    unfold forward at h
    split at h
    · next hbound =>
      injection h with hij
      subst i
      simp only [backward]
      rw [dif_pos (by omega)]
      congr 1
      apply Sigma.ext
      · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change _ + k - k = _; omega)))
      · rfl
    · contradiction
  · intro h
    unfold backward at h
    split at h
    · next hbound =>
      injection h with hij
      subst j
      simp only [forward]
      rw [dif_pos (by have hi := i.1.2.isLt; omega)]
      congr 1
      apply Sigma.ext
      · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change _ - k + k = _; omega)))
      · rfl
    · contradiction

/-- The matrix of multiplication by \(t^k\) in the truncated monomial bases. -/
def shiftMatrix (k : ℕ) : Matrix (Index m) (Index m) R :=
  fun i j => if forward k j = some i then 1 else 0

private theorem mul_shiftMatrix (C : Matrix (Index m) (Index m) R) (k : ℕ)
    (i j : Index m) :
    (C * shiftMatrix (R := R) (m := m) k) i j = (forward k j).elim 0 (fun u => C i u) := by
  simp only [Matrix.mul_apply, shiftMatrix]
  cases h : forward k j with
  | none => simp
  | some u =>
    simp only [Option.some.injEq, Option.elim_some]
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp

private theorem shiftMatrix_mul (C : Matrix (Index m) (Index m) R) (k : ℕ)
    (i j : Index m) :
    (shiftMatrix (R := R) (m := m) k * C) i j = (backward k i).elim 0 (fun u => C u j) := by
  simp only [Matrix.mul_apply, shiftMatrix, forward_eq_some_iff]
  cases h : backward k i with
  | none => simp
  | some u =>
    simp only [Option.some.injEq, Option.elim_some]
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp

private theorem forward_add (a b : ℕ) (j : Index m) :
    forward (a+b) j = (forward b j).bind (forward a) := by
  by_cases hb : j.1.2.val + b < j.1.1.val + 1
  · rw [show forward b j = some ⟨⟨j.1.1, ⟨j.1.2.val + b, hb⟩⟩, j.2⟩ by
      simp [forward, hb]]
    change forward (a+b) j = forward a ⟨⟨j.1.1, ⟨j.1.2.val + b, hb⟩⟩, j.2⟩
    unfold forward
    split
    · next hab =>
      have hba : j.1.2.val + b + a < j.1.1.val + 1 := by omega
      rw [dif_pos hba]
      congr 1
      apply Sigma.ext
      · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
          change j.1.2.val + (a+b) = j.1.2.val + b + a
          omega)))
      · rfl
    · next hab =>
      have hba : ¬ j.1.2.val + b + a < j.1.1.val + 1 := by omega
      rw [dif_neg hba]
  · rw [show forward b j = none by simp [forward, hb]]
    change forward (a+b) j = none
    unfold forward
    rw [dif_neg (by omega)]

private theorem shiftMatrix_zero : shiftMatrix (m := m) (R := R) 0 = 1 := by
  ext i j
  have hj : j.1.2.val + 0 < j.1.1.val + 1 := j.1.2.isLt
  simp only [shiftMatrix, forward, dif_pos hj, Option.some.injEq, Matrix.one_apply]
  rw [show (⟨⟨j.1.1, ⟨j.1.2.val + 0, hj⟩⟩,j.2⟩ : Index m) = j by
    cases j
    rfl]
  simp [eq_comm]

private theorem shiftMatrix_add (a b : ℕ) :
    shiftMatrix (m := m) (R := R) (a+b) = shiftMatrix a * shiftMatrix b := by
  ext i j
  rw [mul_shiftMatrix]
  unfold shiftMatrix
  rw [forward_add]
  cases forward b j <;> simp

private theorem shiftMatrix_pow (k : ℕ) :
    shiftMatrix (m := m) (R := R) 1 ^ k = shiftMatrix k := by
  induction k with
  | zero => rw [pow_zero, shiftMatrix_zero]
  | succ k ih => rw [pow_succ, ih, shiftMatrix_add]

private theorem shiftPower_commute (C : Matrix (Index m) (Index m) R)
    (hC : C * shiftMatrix 1 = shiftMatrix 1 * C) (k : ℕ) :
    C * shiftMatrix k = shiftMatrix k * C := by
  rw [← shiftMatrix_pow]
  exact (show Commute C (shiftMatrix 1) from hC).pow_right k

private theorem forward_from_zero (j : Fin n) (a : Fin (j.val+1)) (v : Fin (m j)) :
    forward a.val (⟨⟨j, 0⟩, v⟩ : Index m) = some ⟨⟨j, a⟩, v⟩ := by
  have h : (0 : Fin (j.val+1)).val + a.val < j.val + 1 := by simpa only [Fin.val_zero, zero_add] using a.isLt
  simp only [forward, dif_pos h, Option.some.injEq]
  exact Sigma.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (by change (0 : Fin (j.val+1)).val + a.val = a.val; simp)))) (by rfl)

private def coefficients (C : Matrix (Index m) (Index m) R)
    (i j : Fin n) (u : Fin (m i)) (v : Fin (m j)) (d : ℕ) : R :=
  if hd : d < i.val+1 then C ⟨⟨i, ⟨d, hd⟩⟩, u⟩ ⟨⟨j, 0⟩, v⟩ else 0

private theorem coefficient_zero_before_annihilator
    (C : Matrix (Index m) (Index m) R) (hC : C * shiftMatrix 1 = shiftMatrix 1 * C)
    (i j : Fin n) (u : Fin (m i)) (v : Fin (m j)) (d : ℕ)
    (h : j.val + d < i.val) : coefficients C i j u v d = 0 := by
  have hi : d < i.val+1 := by omega
  have hi' : d + (j.val+1) < i.val+1 := by omega
  let row : Index m := ⟨⟨i, ⟨d + (j.val+1), hi'⟩⟩, u⟩
  let col : Index m := ⟨⟨j, 0⟩, v⟩
  have hm := congrArg (fun M : Matrix (Index m) (Index m) R => M row col)
    (shiftPower_commute C hC (j.val+1))
  change (C * shiftMatrix (R := R) (m := m) (j.val+1)) row col = (shiftMatrix (R := R) (m := m) (j.val+1) * C) row col at hm
  rw [mul_shiftMatrix, shiftMatrix_mul] at hm
  have hforward : forward (j.val+1) col = none := by
    simp [forward, col]
  have hbackward : backward (j.val+1) row = some ⟨⟨i,⟨d,hi⟩⟩,u⟩ := by
    have hb : j.val+1 ≤ d + (j.val+1) := by omega
    simp only [backward, row, dif_pos hb, Option.some.injEq]
    apply Sigma.ext
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by
        change d + (j.val + 1) - (j.val + 1) = d
        omega)))
    · rfl
  rw [hforward, hbackward] at hm
  simpa [coefficients, hi, col] using hm.symm

/-- Every matrix commuting with the actual direct sum of Jordan shifts
has the monomial-basis coefficient model. -/
theorem commutant_eq_generatorMatrix (C : Matrix (Index m) (Index m) R)
    (hC : C * shiftMatrix 1 = shiftMatrix 1 * C) :
    C = generatorMatrix (coefficients C) := by
  ext row col
  obtain ⟨⟨i, a⟩, u⟩ := row
  obtain ⟨⟨j, b⟩, v⟩ := col
  let row : Index m := ⟨⟨i, a⟩, u⟩
  let col : Index m := ⟨⟨j, 0⟩, v⟩
  have hm := congrArg (fun M : Matrix (Index m) (Index m) R => M row col)
    (shiftPower_commute C hC b.val)
  change (C * shiftMatrix (R := R) (m := m) b.val) row col = (shiftMatrix (R := R) (m := m) b.val * C) row col at hm
  rw [mul_shiftMatrix, shiftMatrix_mul] at hm
  have hforward : forward b.val col = some ⟨⟨j,b⟩,v⟩ := forward_from_zero j b v
  rw [hforward] at hm
  change C row ⟨⟨j,b⟩,v⟩ = (backward b.val row).elim 0 (fun r => C r col) at hm
  change C row ⟨⟨j,b⟩,v⟩ =
    (if b.val ≤ a.val ∧ i.val ≤ j.val + (a.val-b.val)
      then coefficients C i j u v (a.val-b.val) else 0)
  by_cases hb : b.val ≤ a.val
  · have hi : a.val - b.val < i.val+1 := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    have hbackward : backward b.val row = some ⟨⟨i,⟨a.val-b.val,hi⟩⟩,u⟩ := by
      simp [backward, row, hb]
    rw [hbackward] at hm
    have he : C row ⟨⟨j,b⟩,v⟩ = coefficients C i j u v (a.val-b.val) := by
      simpa [coefficients, hi, col] using hm
    by_cases hLen : i.val ≤ j.val + (a.val-b.val)
    · rw [if_pos ⟨hb,hLen⟩]
      exact he
    · rw [if_neg (fun h => hLen h.2), he]
      exact coefficient_zero_before_annihilator C hC i j u v (a.val-b.val) (by omega)
  · rw [if_neg (fun h => hb h.1)]
    simpa [backward, row, hb] using hm

/-- Every coefficient matrix defines an actual endomorphism of the
sum of the truncated Jordan modules. -/
theorem generatorMatrix_commutes
    (c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R) :
    Commute (generatorMatrix c) (shiftMatrix 1) := by
  change generatorMatrix c * shiftMatrix 1 = shiftMatrix 1 * generatorMatrix c
  ext row col
  rw [mul_shiftMatrix, shiftMatrix_mul]
  obtain ⟨⟨i,a⟩,u⟩ := row
  obtain ⟨⟨j,b⟩,v⟩ := col
  by_cases hb : b.val + 1 < j.val + 1
  · have hforward : forward 1 (⟨⟨j,b⟩,v⟩ : Index m) = some ⟨⟨j,⟨b.val+1,hb⟩⟩,v⟩ := by
      simp [forward, hb]
    rw [hforward]
    by_cases ha : 1 ≤ a.val
    · have hi : a.val-1 < i.val+1 := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
      have hbackward : backward 1 (⟨⟨i,a⟩,u⟩ : Index m) = some ⟨⟨i,⟨a.val-1,hi⟩⟩,u⟩ := by
        simp [backward, ha]
      rw [hbackward]
      change (if b.val+1 ≤ a.val ∧ i.val ≤ j.val + (a.val-(b.val+1))
        then c i j u v (a.val-(b.val+1)) else 0) =
        (if b.val ≤ a.val-1 ∧ i.val ≤ j.val + (a.val-1-b.val)
        then c i j u v (a.val-1-b.val) else 0)
      simp only [show a.val-(b.val+1) = a.val-1-b.val by omega,
        show b.val+1 ≤ a.val ↔ b.val ≤ a.val-1 by omega]
    · have hbackward : backward 1 (⟨⟨i,a⟩,u⟩ : Index m) = none := by
        simp [backward, ha]
      rw [hbackward]
      change (if b.val+1 ≤ a.val ∧ i.val ≤ j.val + (a.val-(b.val+1))
        then c i j u v (a.val-(b.val+1)) else 0) = 0
      rw [if_neg (by omega)]
  · have hforward : forward 1 (⟨⟨j,b⟩,v⟩ : Index m) = none := by
      simp [forward, hb]
    rw [hforward]
    by_cases ha : 1 ≤ a.val
    · have hi : a.val-1 < i.val+1 := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
      have hbackward : backward 1 (⟨⟨i,a⟩,u⟩ : Index m) = some ⟨⟨i,⟨a.val-1,hi⟩⟩,u⟩ := by
        simp [backward, ha]
      rw [hbackward]
      change 0 = (if b.val ≤ a.val-1 ∧ i.val ≤ j.val + (a.val-1-b.val)
        then c i j u v (a.val-1-b.val) else 0)
      have hb' := b.isLt
      have ha' := a.isLt
      rw [if_neg (by omega)]
    · have hbackward : backward 1 (⟨⟨i,a⟩,u⟩ : Index m) = none := by
        simp [backward, ha]
      rw [hbackward]
      rfl

/-- A collection of constant blocks can be repeated once per monomial
degree to give a matrix in the Jordan commutant. -/
def constantBlockSection (B : ∀ j : Fin n, Matrix (Fin (m j)) (Fin (m j)) R) :
    Matrix (Index m) (Index m) R :=
  generatorMatrix fun i j u v d =>
    if h : j = i then
      if d = 0 then B i u (h ▸ v) else 0
    else 0

theorem constantBlockSection_commutes (B : ∀ j : Fin n, Matrix (Fin (m j)) (Fin (m j)) R) :
    Commute (constantBlockSection B) (shiftMatrix 1) :=
  generatorMatrix_commutes _

theorem constantBlockSection_right_inverse
    (B : ∀ j : Fin n, Matrix (Fin (m j)) (Fin (m j)) R) :
    constantBlock (constantBlockSection B) = B := by
  funext j
  ext u v
  simp [constantBlock, constantBlockSection, generatorMatrix]

private theorem constantBlockSection_eq_blockDiagonal
    (B : ∀ j : Fin n, Matrix (Fin (m j)) (Fin (m j)) R) :
    constantBlockSection B = Matrix.blockDiagonal' (fun a : Degree n => B a.1) := by
  ext row col
  obtain ⟨⟨i,a⟩,u⟩ := row
  obtain ⟨⟨j,b⟩,v⟩ := col
  by_cases hij : i = j
  · subst j
    by_cases hab : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [constantBlockSection, generatorMatrix]
    · have hkey : (⟨i,a⟩ : Degree n) ≠ ⟨i,b⟩ := by
        intro h
        apply hab
        exact eq_of_heq (Sigma.ext_iff.mp h).2
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkey]
      by_cases hb : b.val ≤ a.val
      · have hdiff : a.val - b.val ≠ 0 := by
          intro h
          have heq : a.val = b.val := by omega
          exact hab (Fin.ext heq)
        simp [constantBlockSection, generatorMatrix, hdiff]
      · simp [constantBlockSection, generatorMatrix, hb]
  · have hkey : (⟨i,a⟩ : Degree n) ≠ ⟨j,b⟩ := fun h => hij (congrArg Sigma.fst h)
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkey]
    simp [constantBlockSection, generatorMatrix, Ne.symm hij]

/-- Repeating the constant blocks is a unital ring homomorphism. -/
def constantBlockRingSection :
    (∀ j : Fin n, Matrix (Fin (m j)) (Fin (m j)) R) →+*
      Matrix (Index m) (Index m) R where
  toFun := constantBlockSection
  map_one' := by
    rw [constantBlockSection_eq_blockDiagonal]
    exact Matrix.blockDiagonal'_one
  map_zero' := by
    rw [constantBlockSection_eq_blockDiagonal]
    exact Matrix.blockDiagonal'_zero
  map_mul' B D := by
    simp only [constantBlockSection_eq_blockDiagonal]
    exact Matrix.blockDiagonal'_mul (fun a : Degree n => B a.1) (fun a : Degree n => D a.1)
  map_add' B D := by
    simp only [constantBlockSection_eq_blockDiagonal]
    exact Matrix.blockDiagonal'_add (fun a : Degree n => B a.1) (fun a : Degree n => D a.1)

/-- The determinant factorization for the actual Jordan-shift commutant. -/
theorem det_of_commutes_with_jordanShift (C : Matrix (Index m) (Index m) R)
    (hC : C * shiftMatrix 1 = shiftMatrix 1 * C) :
    C.det = ∏ j : Fin n, (constantBlock C j).det ^ (j.val+1) := by
  calc
    C.det = (generatorMatrix (coefficients C)).det :=
      congrArg Matrix.det (commutant_eq_generatorMatrix C hC)
    _ = _ := by
      rw [generatorMatrix_det]
      apply Finset.prod_congr rfl
      intro j _
      congr 2

/-- The zero constant-block part of the actual commutant is nilpotent. -/
theorem nilpotent_of_zero_constantBlocks (C : Matrix (Index m) (Index m) R)
    (hC : C * shiftMatrix 1 = shiftMatrix 1 * C)
    (hzero : ∀ j, constantBlock C j = 0) :
    C ^ (2*n) = 0 := by
  conv_lhs => rw [commutant_eq_generatorMatrix C hC]
  apply generatorMatrix_pow_eq_zero
  intro j u v
  simpa [coefficients, constantBlock] using
    congrArg (fun M : Matrix (Fin (m j)) (Fin (m j)) R => M u v) (hzero j)

/-- The commutant of the unipotent Jordan matrix is the commutant of
its nilpotent shift. -/
theorem commutes_unipotentJordan_iff (C : Matrix (Index m) (Index m) R) :
    Commute C (1 + shiftMatrix 1) ↔ Commute C (shiftMatrix 1) := by
  change C * (1 + shiftMatrix 1) = (1 + shiftMatrix 1) * C ↔
    C * shiftMatrix 1 = shiftMatrix 1 * C
  rw [mul_add, add_mul, mul_one, one_mul]
  constructor
  · exact add_left_cancel
  · intro h
    rw [h]

/-- Equal-length constant-block extraction respects multiplication on
the actual Jordan commutant. -/
theorem commutant_constantBlock_mul (C D : Matrix (Index m) (Index m) R) (j : Fin n)
    (hC : C * shiftMatrix 1 = shiftMatrix 1 * C)
    (hD : D * shiftMatrix 1 = shiftMatrix 1 * D) :
    constantBlock (C * D) j = constantBlock C j * constantBlock D j := by
  rw [commutant_eq_generatorMatrix C hC, commutant_eq_generatorMatrix D hD]
  exact constantBlock_mul _ _ j

/-- The zero constant-block kernel of the actual Jordan commutant is
a nilpotent ideal, with arbitrary products of length `2 * n` vanishing. -/
theorem zero_constantBlock_kernel_products (l : List (Matrix (Index m) (Index m) R))
    (hlen : 2 * n ≤ l.length)
    (hl : ∀ C ∈ l, C * shiftMatrix 1 = shiftMatrix 1 * C)
    (hzero : ∀ C ∈ l, ∀ j, constantBlock C j = 0) :
    l.prod = 0 := by
  have hgen : l.map (fun C => generatorMatrix (coefficients C)) = l := by
    calc
      _ = l.map id := List.map_congr_left fun C hC =>
        (commutant_eq_generatorMatrix C (hl C hC)).symm
      _ = l := List.map_id _
  have hp := generatorMatrix_list_prod_eq_zero (l.map coefficients)
    (by simpa only [List.length_map] using hlen) (by
      intro c hc j u v
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
      simpa [coefficients, constantBlock] using
        congrArg (fun M : Matrix (Fin (m j)) (Fin (m j)) R => M u v) (hzero C hC j))
  simpa only [List.map_map, Function.comp_def, hgen] using hp

#print axioms commutant_eq_generatorMatrix
#print axioms generatorMatrix_commutes
#print axioms constantBlockSection_commutes
#print axioms constantBlockSection_right_inverse
#print axioms constantBlockRingSection
#print axioms det_of_commutes_with_jordanShift
#print axioms nilpotent_of_zero_constantBlocks
#print axioms commutes_unipotentJordan_iff
#print axioms commutant_constantBlock_mul
#print axioms zero_constantBlock_kernel_products

end TameJordanCentralizerDet
