module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Scalar commutators on an integral root lattice

Normalize an additive root coefficient by removing the multiple of the
identity fixed by its value at one. On scalars whose commutator is a
multiplication operator, this normalization satisfies the Leibniz rule.
All arguments are on the original lattice. In particular no continuity of
a localization needs to be inferred.
-/
noncomputable section
namespace NewProof.Diagonal

variable {R F : Type*} [CommRing R] [Field F] {r : R →+* F} {t : R} {L : R →+ F}

def SquareLaw (r : R →+* F) (t : R) (L : R →+ F) : Prop :=
  ∀ z : R, ∃ c : F, ∀ x : R,
    L ((1+t*z)^2*x) = r ((1+t*z)^2) * L x + c * r x

def defect (r : R →+* F) (L : R →+ F) : R →+ F where
  toFun x := L x - r x * L 1
  map_zero' := by simp
  map_add' x y := by rw [map_add, map_add]; ring

@[simp] theorem defect_apply (x : R) : defect r L x = L x - r x * L 1 := rfl

@[simp] theorem defect_one : defect r L 1 = 0 := by simp

variable {D : R →+ F} {a b : R}

def LeibnizAt (r : R →+* F) (D : R →+ F) (a : R) : Prop :=
  ∀ x : R, D (a*x) = r a * D x + D a * r x

theorem leibniz_of_scalar {c : F} (h : ∀ x, L (a*x) = r a * L x + c * r x) :
    LeibnizAt r (defect r L) a := by
  intro x
  have hv := h 1
  rw [mul_one, map_one r, mul_one] at hv
  simp only [defect_apply, map_mul, h, hv]
  ring

theorem SquareLaw.leibniz (h : SquareLaw r t L) (z : R) :
    LeibnizAt r (defect r L) ((1+t*z)^2) := by
  obtain ⟨c, hc⟩ := h z
  exact leibniz_of_scalar hc

namespace LeibnizAt

theorem one (h : D 1 = 0) : LeibnizAt r D 1 := by
  intro x; simp [h]

theorem add (ha : LeibnizAt r D a) (hb : LeibnizAt r D b) : LeibnizAt r D (a+b) := by
  intro x
  rw [add_mul, map_add, ha x, hb x, map_add, map_add]
  ring

theorem sub (ha : LeibnizAt r D a) (hb : LeibnizAt r D b) : LeibnizAt r D (a-b) := by
  intro x
  rw [sub_mul, map_sub, ha x, hb x, map_sub, map_sub]
  ring

theorem mul (ha : LeibnizAt r D a) (hb : LeibnizAt r D b) : LeibnizAt r D (a*b) := by
  intro x
  rw [mul_assoc, ha, hb, ha, map_mul, map_mul]
  ring

theorem cancel (ha : LeibnizAt r D a) (hne : r a ≠ 0)
    (hab : LeibnizAt r D (a*b)) : LeibnizAt r D b := by
  intro x
  have he := hab x
  rw [mul_assoc, ha, ha, map_mul r, map_mul r] at he
  apply mul_left_cancel₀ hne
  linear_combination he

theorem pow_step (ha : LeibnizAt r D a) (n : ℕ) :
    D (a^(n+1)) = (n+1 : F) * r a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n+1), ha, ih, map_pow, Nat.cast_succ, pow_succ]
    ring

end LeibnizAt

/-- Odd and zero characteristics. Taking opposite small parameters gives
a nonzero common multiple of every scalar. -/
theorem SquareLaw.all_of_two_ne_zero (h : SquareLaw r t L)
    (ht : r t ≠ 0) (h2 : (2 : F) ≠ 0) (a : R) : LeibnizAt r (defect r L) a := by
  have aux (z : R) : LeibnizAt r (defect r L) ((2*2*t)*z) := by
    rw [show 2*2*t*z = (1+t*z)^2 - (1+t*(-z))^2 by ring]
    exact (h.leibniz z).sub (h.leibniz (-z))
  have hn : r (2*2*t) ≠ 0 := by
    rw [map_mul, map_mul, map_ofNat]
    exact mul_ne_zero (mul_ne_zero h2 h2) ht
  exact (show LeibnizAt r (defect r L) (2*2*t) by simpa using aux 1).cancel hn (aux a)

/-- In characteristic two a difference of square ratios and one
gives every square after cancelling t². -/
theorem SquareLaw.squares_of_two_eq_zero (h : SquareLaw r t L)
    (ht : r t ≠ 0) (h2 : (2 : R) = 0) (a : R) : LeibnizAt r (defect r L) (a^2) := by
  have aux (z : R) : LeibnizAt r (defect r L) (t^2*z^2) := by
    rw [show t^2*z^2 = (1+t*z)^2 - 1 by rw [add_sq, h2]; ring]
    exact (h.leibniz z).sub (.one defect_one)
  have hn : r (t^2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht
  exact (show LeibnizAt r (defect r L) (t^2) by simpa using aux 1).cancel hn (aux a)

end NewProof.Diagonal
