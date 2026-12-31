module

public import NewProof.DiagonalCommutator
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Equal characteristic linearity

On the constant field the Leibniz rule and a^q = a kill the defect.
In characteristic two every constant is a square. The marked diagonal
supplies commutation with X, and polynomial density finishes the argument.
-/
noncomputable section
namespace NewProof.Diagonal

variable {R F k : Type*} [CommRing R] [Field F] [Field k] [Finite k]
    {r : R →+* F} {t : R} {L : R →+ F}

theorem SquareLaw.constant (h : SquareLaw r t L) (hr : Function.Injective r) (ht : r t ≠ 0)
    (ι : k →+* R) (a : k) : L (ι a) = r (ι a) * L 1 := by
  classical
  let := Fintype.ofFinite k
  have ha : LeibnizAt r (defect r L) (ι a) := by
    by_cases h2 : (2 : F) = 0
    · have hR : (2 : R) = 0 := hr (by rw [map_ofNat, map_zero, h2])
      have hk : (2 : k) = 0 := (r.comp ι).injective (by rw [map_ofNat, map_zero, h2])
      have hinj : Function.Injective (fun x : k => x^2) := by
        intro x y he
        change x^2 = y^2 at he
        have hz : (x-y)^2 = 0 := by rw [sub_sq, hk, he]; ring_nf; simp [hk]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
      obtain ⟨b, hb⟩ := Finite.surjective_of_injective hinj a
      change b^2 = a at hb
      rw [← hb, map_pow]
      exact h.squares_of_two_eq_zero ht hR (ι b)
    · exact h.all_of_two_ne_zero ht h2 (ι a)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := k)).ne'
  have hz : (m+1 : F) = 0 := by
    have hh := congrArg (r.comp ι) (FiniteField.cast_card_eq_zero k)
    rw [map_natCast, map_zero, hm, Nat.cast_succ] at hh
    exact hh
  have hp := ha.pow_step m
  change Fintype.card k = m + 1 at hm
  rw [← hm, ← map_pow, FiniteField.pow_card, hz, zero_mul, zero_mul] at hp
  exact sub_eq_zero.mp hp

open PowerSeries
open scoped PowerSeries.WithPiTopology

theorem powerSeries_linearity [TopologicalSpace k] [TopologicalSpace F]
    [T2Space F] [IsTopologicalRing F]
    {φ : k⟦X⟧ →+* F} {M : k⟦X⟧ →+ F}
    (hinj : Function.Injective φ) (hφ : Continuous φ) (hM : Continuous M)
    (hsq : SquareLaw φ X M) (hX : ∀ x, M (X*x) = φ X * M x) :
    ∀ x, M x = φ x * M 1 := by
  have ht : φ X ≠ 0 := fun h => X_ne_zero (hinj (h.trans (map_zero φ).symm))
  have he : (fun x => M x) = fun x => φ x * M 1 := by
    apply (WithPiTopology.denseRange_toPowerSeries k).equalizer hM (hφ.mul continuous_const)
    funext p
    change M (Polynomial.toPowerSeries p) = φ (Polynomial.toPowerSeries p) * M 1
    induction p using Polynomial.induction_on with
    | C a =>
      change M (↑(Polynomial.C a) : k⟦X⟧) = φ (↑(Polynomial.C a) : k⟦X⟧) * M 1
      rw [Polynomial.coe_C]
      exact hsq.constant hinj ht PowerSeries.C a
    | add p q hp hq =>
      rw [Polynomial.coe_add, map_add, map_add, hp, hq, add_mul]
    | monomial n a ih =>
      have hp : Polynomial.C a * Polynomial.X ^ (n+1) =
          Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by ring
      rw [hp, Polynomial.coe_mul]
      have hx : Polynomial.toPowerSeries (Polynomial.X : Polynomial k) = (X : k⟦X⟧) :=
        Polynomial.coe_X
      rw [hx, hX, ih, map_mul φ, mul_assoc]
  exact congrFun he

#print axioms powerSeries_linearity

end NewProof.Diagonal
