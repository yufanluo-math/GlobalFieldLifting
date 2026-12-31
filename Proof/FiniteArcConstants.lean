module

public import Mathlib

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

set_option maxHeartbeats 1500000

/-- A map from a finite field into a power series ring lands in the constant
series, with the prescribed residue-field map. -/
theorem ringHom_finiteField_powerSeries_eq_constant {p : ℕ} [Fact p.Prime]
    {k l : Type*} [Field k] [Finite k] [CharP k p] [Field l]
    (g : k →+* PowerSeries l) : g = PowerSeries.C.comp (PowerSeries.constantCoeff.comp g) := by
  classical
  let : Fintype k := Fintype.ofFinite k
  let : CharP (PowerSeries l) p := charP_of_injective_ringHom g.injective p
  obtain ⟨n, _, hn⟩ := FiniteField.card k p
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  apply RingHom.ext
  intro a
  let x := g a
  let y := PowerSeries.C (PowerSeries.constantCoeff (g a))
  have hx : x ^ q = x := by
    dsimp [x, q]
    rw [← map_pow, FiniteField.pow_card]
  have hy : y ^ q = y := by
    dsimp [y, q]
    rw [← map_pow, ← map_pow, ← map_pow, FiniteField.pow_card]
  let d := x - y
  have hd : d ^ q = d := by
    change (x - y) ^ (Fintype.card k) = x - y
    rw [hn, sub_pow_char_pow, ← hn]
    exact congrArg₂ (· - ·) hx hy
  have hc : PowerSeries.constantCoeff d = 0 := by simp [d, x, y]
  have hz : d * (d ^ (q - 1) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq.le, hd, sub_self]
  have hu : IsUnit (d ^ (q - 1) - 1) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub, map_pow, hc, zero_pow (by omega), map_one, zero_sub]
    exact isUnit_one.neg
  have hz' : (d ^ (q - 1) - 1) * d = 0 := by rw [mul_comm]; exact hz
  have hd0 : d = 0 := (hu.mul_right_eq_zero).mp hz'
  change x = y
  exact sub_eq_zero.mp hd0

#print axioms ringHom_finiteField_powerSeries_eq_constant

end LiftingCharZero.FormalArc
