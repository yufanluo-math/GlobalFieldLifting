module

public import NewProof.GradedBasic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Determinant and trace for arbitrary ideal layers. The square-zero ideal here
need not be cyclic. A one-row correction gives the reverse inclusion. -/
noncomputable section
namespace NewProof.Graded
open Matrix IsLocalRing
variable {R ι : Type*} [CommRing R]

theorem prod_linear (s : Finset ι) (f : ι → R) (hf : ∀ i j, f i * f j = 0) :
    (∏ i ∈ s, (1 + f i)) = 1 + ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hz : f i * ∑ j ∈ s, f j = 0 := by simp [Finset.mul_sum, hf]
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, add_mul, one_mul,
      mul_add, mul_one, hz]
    abel

variable [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι R
variable {X : Matrix ι ι R} {I : Ideal R} {r : ℕ} {A : GL ι R}

theorem det_square_zero (h : ∀ i j k l, X i j * X k l = 0) :
    (1+X).det = 1 + X.trace := by
  classical
  rw [det_apply', Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simpa [Matrix.trace] using prod_linear Finset.univ (fun i => X i i)
      (fun i j => h i i j j)
  · intro σ _ hσ
    obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! hall
      exact hσ (Equiv.ext hall)
    have hj : σ (σ i) ≠ σ i := fun h' => hi (σ.injective h')
    have hm : σ i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩
    let f := fun j => (1+X) (σ j) j
    have hz : f i * f (σ i) = 0 := by
      dsimp only [f]
      rw [Matrix.add_apply, Matrix.add_apply, one_apply_ne hi, one_apply_ne hj, zero_add, zero_add, h]
    have hp : (∏ j, f j) = 0 := by
      rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i), ← Finset.mul_prod_erase _ f hm,
        ← mul_assoc, hz, zero_mul]
    exact mul_eq_zero_of_right _ hp
  · simp

theorem det_mod_next (hr : 1 ≤ r) (hx : Deep I r X) :
    (1+X).det - (1+X.trace) ∈ I ^ (r+1) := by
  let q := Ideal.Quotient.mk (I ^ (r+1))
  have hh : ∀ i j k l, q.mapMatrix X i j * q.mapMatrix X k l = 0 := by
    intro i j k l
    change q (X i j) * q (X k l) = 0
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.pow_le_pow_right (I := I) (show r+1 ≤ r+r by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul (hx i j) (hx k l)
  apply Ideal.Quotient.eq.mp
  change q (1+X).det = q (1+X.trace)
  rw [RingHom.map_det, map_add, map_one, map_add, map_one, AddMonoidHom.map_trace]
  exact det_square_zero hh

theorem trace_gamma (hr : 1 ≤ r) (ha : A ∈ gamma I r) :
    (A.val-1).trace ∈ I ^ (r+1) := by
  obtain ⟨hx,hd⟩ := mem_gamma.mp ha
  have hd' : A.val.det = 1 := congrArg Units.val hd
  have h := det_mod_next hr hx
  rw [add_sub_cancel, hd', show (1 : R) - (1 + (A.val-1).trace) = -(A.val-1).trace by abel] at h
  exact (I ^ (r+1)).neg_mem_iff.mp h

theorem trace_term_gamma (hr : 1 ≤ r) (hx : Term I r (gamma I r) X) :
    X.trace ∈ I ^ (r+1) := by
  obtain ⟨-, A, ha, he⟩ := hx
  have h := (I ^ (r+1)).sub_mem (trace_gamma hr ha) he.trace
  simpa only [trace_sub, sub_sub_cancel] using h

variable [IsLocalRing R]

theorem correct_one_row_zeros (i₀ : ι) (hI : I ≤ maximalIdeal R)
    (hx : X.det - 1 ∈ I) :
    ∃ A : GL ι R, GeneralLinearGroup.det A = 1 ∧ (∀ i j, (A.val-X) i j ∈ I) ∧
      ∀ i j, X i j = 0 → A.val i j = 0 := by
  have hu : IsUnit X.det := by
    apply isUnit_of_mem_nonunits_one_sub_self
    apply (mem_maximalIdeal _).mp
    rw [← neg_sub]
    exact hI (I.neg_mem hx)
  let u : R := (hu.unit⁻¹ : Rˣ).val
  have huD : u * X.det = 1 := hu.unit.inv_val
  have hum : u-1 ∈ I := by
    have h := I.mul_mem_left u hx
    rw [mul_sub, huD, mul_one] at h
    rw [← neg_sub]
    exact I.neg_mem h
  let Y := X.updateRow i₀ (u • X i₀)
  have hy : Y.det = 1 := by
    unfold Y; rw [det_updateRow_smul, updateRow_eq_self, huD]
  have hyu := (isUnit_iff_isUnit_det Y).mpr (by rw [hy]; exact isUnit_one)
  refine ⟨hyu.unit, Units.ext hy, ?_, ?_⟩
  · intro i j
    change Y i j - X i j ∈ I
    dsimp only [Y]
    by_cases hi : i = i₀
    · subst i
      rw [updateRow_self, Pi.smul_apply, smul_eq_mul, ← sub_one_mul]
      exact I.mul_mem_right _ hum
    · rw [updateRow_ne hi, sub_self]
      exact I.zero_mem
  · intro i j hij
    change Y i j = 0
    dsimp only [Y]
    by_cases hi : i = i₀
    · subst i
      rw [updateRow_self, Pi.smul_apply, hij, smul_zero]
    · rw [updateRow_ne hi, hij]

theorem correct_one_row (i₀ : ι) (hI : I ≤ maximalIdeal R)
    (hx : X.det - 1 ∈ I) :
    ∃ A : GL ι R, GeneralLinearGroup.det A = 1 ∧ ∀ i j, (A.val-X) i j ∈ I := by
  obtain ⟨A,hA,he,_⟩ := correct_one_row_zeros i₀ hI hx
  exact ⟨A,hA,he⟩

theorem gamma_covers (i₀ : ι) (hI : I ≤ maximalIdeal R) (hr : 1 ≤ r) :
    Covers (ι := ι) I r (gamma I r) := by
  intro X hx ht
  have hd := (I ^ (r+1)).add_mem (det_mod_next hr hx) ht
  rw [show (1+X).det - (1+X.trace) + X.trace = (1+X).det-1 by abel] at hd
  obtain ⟨A,ha,he⟩ := correct_one_row i₀ ((Ideal.pow_le_self (by omega)).trans hI) hd
  have he' : Deep I (r+1) (A.val-1-X) := by
    rw [sub_sub]
    exact he
  exact ⟨hx,A,mem_gamma.mpr ⟨hx.recover he',ha⟩,he'⟩

theorem gamma_term_iff (i₀ : ι) (hI : I ≤ maximalIdeal R) (hr : 1 ≤ r) :
    Term I r (gamma I r) X ↔ Deep I r X ∧ X.trace ∈ I ^ (r+1) :=
  ⟨fun h => ⟨h.1,trace_term_gamma hr h⟩,fun h => gamma_covers i₀ hI hr X h.1 h.2⟩

end NewProof.Graded
