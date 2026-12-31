module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Tactic.NoncommRing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The dyadic Frobenius block of §4. The size is n+2. All eigenvalues
after the second one may coincide. The projector numerator is calculated
without diagonalizing that repeated-eigenvalue part. -/
noncomputable section
namespace NewProof.Local
open Matrix
variable {R k : Type} [CommRing R] [CommRing k] {n : ℕ}

def upperShift (R : Type) [CommRing R] (l : ℕ) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun i j => if i.val+1 = j.val then 1 else 0

def eigen (ξ : Rˣ) (i : Fin (n+2)) : R :=
  if i.val = 0 then ξ.val else if i.val = 1 then (ξ⁻¹).val else 1

def dyadicBlock (ξ : Rˣ) (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R :=
  diagonal (eigen ξ) + upperShift R (n+2)

def numerator (ξ : Rˣ) (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) R :=
  (dyadicBlock ξ n - (ξ⁻¹).val • 1) * (dyadicBlock ξ n - 1)^n

def denominator (ξ : Rˣ) (n : ℕ) : R :=
  (ξ.val - (ξ⁻¹).val) * (ξ.val - 1)^n

theorem shift_diag {l : ℕ} (i : Fin l) : upperShift R l i i = 0 :=
  if_neg (Nat.succ_ne_self i.val)

theorem block_diag (ξ : Rˣ) (i : Fin (n+2)) : dyadicBlock ξ n i i = eigen ξ i := by
  rw [dyadicBlock,Matrix.add_apply,diagonal_apply_eq,shift_diag,add_zero]

theorem block_upper (ξ : Rˣ) (n : ℕ) : (dyadicBlock ξ n).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [dyadicBlock,Matrix.add_apply,diagonal_apply_ne _ hij.ne',zero_add]
  exact if_neg (by omega)

theorem block_det (ξ : Rˣ) (n : ℕ) : (dyadicBlock ξ n).det = 1 := by
  rw [det_of_isUpperTriangular (block_upper ξ n)]
  simp only [block_diag]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  have h (i : Fin n) : eigen ξ i.succ.succ = 1 := by
    simp only [eigen,Fin.val_succ,if_neg (show i.val+1+1 ≠ 0 by omega),
      if_neg (show i.val+1+1 ≠ 1 by omega)]
  simp only [h,Finset.prod_const_one,mul_one]
  exact ξ.val_inv

theorem map_shift (q : R →+* k) (l : ℕ) :
    q.mapMatrix (upperShift R l) = upperShift k l := by
  ext i j
  simp [upperShift,apply_ite q]

theorem block_residual {ξ : Rˣ} (q : R →+* k) (h : q ξ.val = 1) (n : ℕ) :
    q.mapMatrix (dyadicBlock ξ n) = 1 + upperShift k (n+2) := by
  have h' : q (ξ⁻¹).val = 1 := by
    have he := congrArg q ξ.val_inv
    rwa [map_mul,h,one_mul,map_one] at he
  rw [dyadicBlock,map_add,map_shift]
  congr 1
  ext i j
  simp [diagonal_apply,Matrix.one_apply,eigen,apply_ite q,h,h']

theorem first_column (ξ : Rˣ) (n : ℕ) {i : Fin (n+2)} (hi : i ≠ 0) :
    dyadicBlock ξ n i 0 = 0 := by
  rw [dyadicBlock,Matrix.add_apply,diagonal_apply_ne _ hi,zero_add]
  simp [upperShift]

theorem first_prod {l : ℕ} {A B : Matrix (Fin (l+1)) (Fin (l+1)) R}
    (h : ∀ i ≠ 0, B i 0 = 0) : (A*B) 0 0 = A 0 0 * B 0 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  intro i _ hi
  rw [h i hi,mul_zero]

theorem numerator_first (ξ : Rˣ) (n : ℕ) : numerator ξ n 0 0 = denominator ξ n := by
  let V := dyadicBlock ξ n - 1
  have hv (i : Fin (n+2)) (hi : i ≠ 0) : V i 0 = 0 := by
    rw [show V = dyadicBlock ξ n - 1 from rfl,Matrix.sub_apply,first_column ξ n hi,
      one_apply_ne hi,sub_zero]
  have he : V 0 0 = ξ.val-1 := by
    dsimp only [V]
    rw [Matrix.sub_apply,block_diag,one_apply_eq]; rfl
  have hp (A : Matrix (Fin (n+2)) (Fin (n+2)) R) (m : ℕ) :
      (A * V^m) 0 0 = A 0 0 * (ξ.val-1)^m := by
    induction m with
    | zero => rw [pow_zero,pow_zero,mul_one,mul_one]
    | succ m ih => rw [pow_succ,← mul_assoc,first_prod hv,ih,he,pow_succ,mul_assoc]
  rw [numerator,hp,Matrix.sub_apply,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,block_diag]
  rfl

theorem nil_rows (ξ : Rˣ) {i j : Fin (n+2)} (hi : 2 ≤ i.val) (m : ℕ)
    (hij : i.val+m ≠ j.val) : ((dyadicBlock ξ n - 1)^m) i j = 0 := by
  induction m generalizing i with
  | zero =>
    rw [pow_zero,one_apply_ne]
    exact fun h => hij (congrArg Fin.val h)
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.val+1 = k.val
    · rw [ih (by omega) (by omega),mul_zero]
    · have he : eigen ξ i = 1 := by rw [eigen,if_neg (by omega),if_neg (by omega)]
      rw [Matrix.sub_apply,dyadicBlock,Matrix.add_apply,diagonal_apply,he,Matrix.one_apply,
        show upperShift R (n+2) i k = 0 from if_neg hk,add_zero,sub_self,zero_mul]

theorem numerator_rows (ξ : Rˣ) {i : Fin (n+2)} (hi : i ≠ 0) (j : Fin (n+2)) :
    numerator ξ n i j = 0 := by
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  rw [numerator,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : 2 ≤ k.val
  · rw [nil_rows ξ hk n (by omega),mul_zero]
  by_cases he : i = k
  · subst k
    have h : eigen ξ i = (ξ⁻¹).val := by rw [eigen,if_neg (by omega),if_pos (by omega)]
    rw [Matrix.sub_apply,block_diag,h,Matrix.smul_apply,one_apply_eq,smul_eq_mul,mul_one,
      sub_self,zero_mul]
  · have h : dyadicBlock ξ n i k = 0 := block_upper ξ n (i:=i) (j:=k) (by
      change k < i
      omega)
    rw [Matrix.sub_apply,h,Matrix.smul_apply,one_apply_ne he,smul_zero,sub_zero,zero_mul]

theorem numerator_commute (ξ : Rˣ) (n : ℕ) :
    Commute (dyadicBlock ξ n) (numerator ξ n) :=
  ((Commute.refl _).sub_right ((Commute.one_right _).smul_right (ξ⁻¹).val)).mul_right
    (((Commute.refl _).sub_right (Commute.one_right _)).pow_right n)

end NewProof.Local
