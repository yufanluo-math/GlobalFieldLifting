module

public import NewProof.LocalJordan
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Clearing the dyadic denominator. The integral multiple of the spectral
projector is constructed directly, including its row support and the exact
determinant, so no diagonalizability of the full block is needed. -/
noncomputable section
namespace NewProof.Local
open Matrix IsDiscreteValuationRing IsLocalRing
variable {R : Type} [CommRing R] {n : ℕ}

theorem first_row_mul {A B : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (ha : ∀ i ≠ 0, ∀ j, A i j = 0) (hb : ∀ i ≠ 0, ∀ j, B i j = 0) :
    A * B = A 0 0 • B := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Matrix.smul_apply,smul_eq_mul]
    by_cases hi : i = 0
    · subst i; rfl
    · rw [ha i hi,hb i hi,zero_mul,mul_zero]
  · intro k _ hk
    rw [hb k hk,mul_zero]

theorem first_row_det {A : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (ha : ∀ i ≠ 0, ∀ j, A i j = 0) : (1-A).det = 1-A 0 0 := by
  have ht : (1-A).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    have hi : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hij).ne'
    rw [Matrix.sub_apply,one_apply_ne hij.ne',ha i hi,sub_zero]
  rw [det_of_isUpperTriangular ht,Fin.prod_univ_succ]
  simp [ha,Fin.succ_ne_zero]

theorem first_row_involution {A : Matrix (Fin (n+1)) (Fin (n+1)) R}
    (ha : ∀ i ≠ 0, ∀ j, A i j = 0) (he : A 0 0 = 2) :
    (1-A)*(1-A) = 1 ∧ (1-A).det = -1 := by
  constructor
  · rw [sub_mul,mul_sub A,one_mul,mul_one,first_row_mul ha ha,he,two_smul]; abel
  · rw [first_row_det ha,he]; ring

variable [IsDomain R] [IsDiscreteValuationRing R] {ξ : Rˣ} {e : ℕ}

theorem gap_plus (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : 1 < e) : addVal R (ξ.val+1) = 1 := by
  have h : addVal R (ξ.val-1) = 1 := by simpa using hξ.addVal_pow 1
  have hlt : addVal R (ξ.val-1) < addVal R 2 := by rw [h,h2]; exact_mod_cast he
  rw [show ξ.val+1 = ξ.val-1+2 by ring,(addVal R).map_add_eq_of_lt_left hlt,h]

theorem gap_inverse (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : 1 < e) : addVal R (ξ.val-(ξ⁻¹).val) = 2 := by
  have h : addVal R (ξ.val-1) = 1 := by simpa using hξ.addVal_pow 1
  have hx : ξ.val-(ξ⁻¹).val = (ξ.val-1)*(ξ.val+1)*(ξ⁻¹).val := by
    apply (mul_left_cancel₀ ξ.ne_zero)
    have hinv : ξ.val * (ξ⁻¹).val = 1 := ξ.val_inv
    rw [mul_sub,hinv,mul_left_comm ξ.val _ (ξ⁻¹).val,hinv]
    ring
  rw [hx,addVal_mul,addVal_mul,h,gap_plus hξ h2 he,
    addVal_eq_zero_iff.mpr (ξ⁻¹).isUnit,add_zero,one_add_one_eq_two]

theorem denominator_value (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : 1 < e) (n : ℕ) : addVal R (denominator ξ n) = ↑(n+2) := by
  rw [denominator,addVal_mul,gap_inverse hξ h2 he,hξ.addVal_pow,add_comm,Nat.cast_add,
    Nat.cast_ofNat]

theorem denominator_clear (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : n+2 < e) : ∃ c ∈ maximalIdeal R, c * denominator ξ n = 2 := by
  have h : addVal R (ξ.val-1) = 1 := by simpa using hξ.addVal_pow 1
  have hd : denominator ξ n * (ξ.val-1) ∣ (2:R) := by
    rw [← addVal_le_iff_dvd,addVal_mul,h,denominator_value hξ h2 (by omega),h2]
    exact_mod_cast he
  obtain ⟨x,hx⟩ := hd
  refine ⟨(ξ.val-1)*x,?_,?_⟩
  · rw [hξ.maximalIdeal_eq,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  · rw [hx]; ring

theorem numerator_congr {c : R} (hc : c ∈ maximalIdeal R) (ξ : Rˣ) (n : ℕ) :
    (residue R).mapMatrix (c • numerator ξ n) = 0 := by
  have hz : residue R c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
  ext i j
  change residue R (c * numerator ξ n i j) = 0
  rw [map_mul,hz,zero_mul]

/-- The integral matrix B is twice the spectral projector onto the first
line. The last four properties give the quadratic twist and its reduction. -/
theorem integral_projector (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : n+2 < e) :
    ∃ (c : R) (B : Matrix (Fin (n+2)) (Fin (n+2)) R),
      c ∈ maximalIdeal R ∧ c * denominator ξ n = 2 ∧ B = c • numerator ξ n ∧
      B 0 0 = 2 ∧ (∀ i ≠ 0, ∀ j, B i j = 0) ∧ B*B = (2:R) • B ∧
      Commute (dyadicBlock ξ n) B ∧ (residue R).mapMatrix B = 0 ∧
      (1-B)*(1-B) = 1 ∧ (1-B).det = -1 := by
  obtain ⟨c,hc,hd⟩ := denominator_clear hξ h2 he
  let B := c • numerator ξ n
  have hb : B 0 0 = 2 := by dsimp only [B]; rw [Matrix.smul_apply,numerator_first]; exact hd
  have hz (i : Fin (n+2)) (hi : i ≠ 0) (j) : B i j = 0 := by
    dsimp only [B]; rw [Matrix.smul_apply,numerator_rows ξ hi,smul_zero]
  refine ⟨c,B,hc,hd,rfl,hb,hz,?_,(numerator_commute ξ n).smul_right c,
    numerator_congr hc ξ n,first_row_involution hz hb⟩
  rw [first_row_mul hz hz,hb]

end NewProof.Local
