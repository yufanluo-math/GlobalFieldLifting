module

public import NewProof.DiagonalCommutator
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Mixed characteristic linearity on the integral lattice

The derivative of a least-degree nonzero annihilating polynomial cannot
vanish at the point. This argument works over an integral base and does not
require a monic annihilator.
-/
noncomputable section
namespace NewProof.Diagonal
open Polynomial

variable {R F K : Type*} [CommRing R] [Field F] [CommRing K] [Algebra K R]
  {r : R →+* F} {L D : R →+ F} {t : R}

theorem exists_simple_relation [IsAddTorsionFree K]
    (hinj : Function.Injective (algebraMap K R)) {x : R} (hx : IsAlgebraic K x) :
    ∃ p : K[X], aeval x p = 0 ∧ aeval x (derivative p) ≠ 0 := by
  classical
  have h : ∃ n : ℕ, ∃ p : K[X], p ≠ 0 ∧ aeval x p = 0 ∧ p.natDegree = n := by
    obtain ⟨p, hp, hpx⟩ := hx
    exact ⟨_, p, hp, hpx, rfl⟩
  obtain ⟨p, hp, he, heq⟩ := Nat.find_spec h
  have hd : p.natDegree ≠ 0 := by
    intro hd
    obtain ⟨z, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
    rw [aeval_C] at he
    have hz := hinj (he.trans (map_zero _).symm)
    exact hp (by rw [hz, map_zero])
  refine ⟨p, he, fun hz => ?_⟩
  have hl := Nat.find_min' h (m := (derivative p).natDegree)
    ⟨derivative p, fun h0 => hd (derivative_eq_zero.mp h0), hz, rfl⟩
  rw [← heq] at hl
  exact (natDegree_derivative_lt hd).not_ge hl

theorem leibniz_aeval (hK : ∀ z : K, D (algebraMap K R z) = 0)
    {x : R} (hx : LeibnizAt r D x) (p : K[X]) :
    D (aeval x p) = r (aeval x (derivative p)) * D x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hK]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul]
  | monomial n a ih =>
    rw [show C a * X ^ (n+1) = X * (C a * X ^ n) by ring]
    rw [map_mul (aeval x), aeval_X, hx, ih, derivative_mul (f := (X : K[X])), derivative_X]
    simp only [one_mul, map_add, map_mul, aeval_X]
    ring

theorem padic_linearity (p : ℕ) [Fact p.Prime] [CharZero F]
    [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [TopologicalSpace R]
    [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R]
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hcont : Continuous (algebraMap ℤ_[p] R))
    (hr : Function.Injective r) (hc : Continuous r) (ht : r t ≠ 0)
    (hL : Continuous L) (hsq : SquareLaw r t L) :
    ∀ x, L x = r x * L 1 := by
  have hd : Continuous (defect r L) := hL.sub (hc.mul continuous_const)
  have hK (z : ℤ_[p]) : defect r L (algebraMap ℤ_[p] R z) = 0 := by
    refine DenseRange.induction_on (p := fun u : ℤ_[p] =>
      defect r L (algebraMap ℤ_[p] R u) = 0) PadicInt.denseRange_natCast z
      (isClosed_eq (hd.comp hcont) continuous_const) ?_
    intro m
    rw [map_natCast, ← nsmul_one, map_nsmul, defect_one, smul_zero]
  intro x
  obtain ⟨q, hq, hq'⟩ := exists_simple_relation hinj (Algebra.IsAlgebraic.isAlgebraic x)
  have he := leibniz_aeval hK (hsq.all_of_two_ne_zero ht (by exact two_ne_zero) x) q
  rw [hq, map_zero] at he
  exact sub_eq_zero.mp <| (mul_eq_zero.mp he.symm).resolve_left
    (fun hz => hq' (hr (hz.trans (map_zero _).symm)))

#print axioms padic_linearity
end NewProof.Diagonal
