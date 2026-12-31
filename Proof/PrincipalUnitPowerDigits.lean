module

public import PrincipalAdicDepthShift
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-! The p-th power of a deep principal unit has the same leading digit
one level deeper, also at p = 2. -/

namespace LiftingAudit

variable {R : Type*} [CommRing R] (p : ℕ)

local notation "w" => (p : R)

abbrev principalUnitLevel (m : ℕ) := Units.map (principalAdicMk w m).toMonoidHom

theorem principalUnitLevel_reduce {m n : ℕ} (hmn : m ≤ n) (u : Rˣ) :
    Units.map (principalAdicReduce w hmn).toMonoidHom (principalUnitLevel p n u) =
      principalUnitLevel p m u := rfl

theorem principalUnitLevel_one_iff_sub_mem (m : ℕ) (u : Rˣ) :
    principalUnitLevel p m u = 1 ↔ u.val - 1 ∈ (principalAdicIdeal w) ^ m := by
  rw [Units.ext_iff]
  change principalAdicMk w m u.val = 1 ↔ u.val - 1 ∈ _
  rw [← map_one (principalAdicMk w m), ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]

theorem principalUnitLevel_one_iff (m : ℕ) (u : Rˣ) :
    principalUnitLevel p m u = 1 ↔ ∃ x : R, u.val = 1 + w ^ m * x := by
  rw [principalUnitLevel_one_iff_sub_mem, principalAdic_mem_pow_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx, add_comm, sub_add_cancel]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx, add_sub_cancel_left]⟩

private theorem one_add_pow_of_mul_self_zero {A : Type*} [CommRing A] {x : A}
    (hx : x * x = 0) (k : ℕ) : (1 + x) ^ k = 1 + (k : A) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc, hx, mul_zero, add_zero]
    abel

theorem principalUnit_natPower_digit (m t : ℕ) (ht : t ≤ m) (u : Rˣ) {x : R}
    (hx : u.val = 1 + w ^ m * x) (k : ℕ) :
    principalAdicMk w (m + t) (u.val ^ k) =
      principalAdicMk w (m + t) (1 + w ^ m * ((k : R) * x)) := by
  let q := principalAdicMk w (m + t)
  let y := q (w ^ m * x)
  have hy : y * y = 0 := by
    change q (w ^ m * x) * q (w ^ m * x) = 0
    rw [← principalAdicShift_mk]
    exact principalAdicShift_mul_zero w ht _ _
  change q (u.val ^ k) = _
  rw [map_pow, hx, map_add, map_one, one_add_pow_of_mul_self_zero hy]
  change 1 + (k : PrincipalAdicQuotient w (m + t)) * q (w ^ m * x) =
    q (1 + w ^ m * ((k : R) * x))
  simp only [map_add, map_one, map_mul, map_natCast]
  ring

theorem principalUnit_pPower_digit (m : ℕ) (hm : 2 ≤ m) (u : Rˣ) {x : R}
    (hx : u.val = 1 + w ^ m * x) :
    ∃ y : R, (u ^ p).val = 1 + w ^ (m + 1) * y ∧ w ∣ y - x := by
  let q := principalAdicMk w (m + 2)
  have h := principalUnit_natPower_digit p m 2 hm u hx p
  have h' : q (u.val ^ p) = q (1 + w ^ (m + 1) * x) := by
    rw [show w ^ (m + 1) * x = w ^ m * (w * x) by rw [pow_succ, mul_assoc]]
    exact h
  have hd : w ^ (m + 2) ∣ u.val ^ p - (1 + w ^ (m + 1) * x) := by
    apply (principalAdic_mem_pow_iff w).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (u.val ^ p - (1 + w ^ (m + 1) * x)) = 0
    rw [map_sub, h', sub_self]
  obtain ⟨z, hz⟩ := hd
  refine ⟨x + w * z, ?_, ⟨z, by rw [add_sub_cancel_left]⟩⟩
  change u.val ^ p = _
  rw [sub_eq_iff_eq_add] at hz
  rw [hz, show m + 2 = (m + 1) + 1 by omega, pow_succ]
  ring

#print axioms principalUnitLevel_one_iff
#print axioms principalUnit_natPower_digit
#print axioms principalUnit_pPower_digit

end LiftingAudit
