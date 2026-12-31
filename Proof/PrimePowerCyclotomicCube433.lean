module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section


/-! The cyclotomic ramification identity in any domain containing the chosen
primitive root. -/

noncomputable section

namespace LiftingAudit

open Polynomial

set_option Elab.async false

variable {O : Type*} [CommRing O] [IsDomain O]

/-- Each factor of the cyclotomic polynomial at one generates the same
principal ideal as the original primitive root minus one. -/
theorem span_prime_of_primitive_primePower433 (p : ℕ) [Fact p.Prime] (z : O) (n : ℕ)
    (hz : IsPrimitiveRoot z (p ^ (n + 1))) :
    Ideal.span ({(p : O)} : Set O) = Ideal.span ({z - 1} : Set O) ^ (p ^ (n + 1)).totient := by
  let N := p ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : p.Prime).pos _
  let : NeZero N := ⟨hN.ne'⟩
  let pI : O →* Ideal O :=
    { toFun := fun x => Ideal.span ({x} : Set O)
      map_one' := by rw [Ideal.span_singleton_one, Ideal.one_eq_top]
      map_mul' := fun x y => (Ideal.span_singleton_mul_span_singleton x y).symm }
  have hf (y : O) (hy : y ∈ primitiveRoots N O) : pI (1 - y) = pI (z - 1) := by
    have hy' := (mem_primitiveRoots hN).mp hy
    obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hy'.pow_eq_one
    obtain ⟨j, _, hj⟩ := hy'.eq_pow_of_pow_eq_one hz.pow_eq_one
    have hi' : z - 1 ∣ y - 1 := by
      rw [← hi]
      exact sub_one_dvd_pow_sub_one z i
    have hj' : y - 1 ∣ z - 1 := by
      rw [← hj]
      exact sub_one_dvd_pow_sub_one y j
    change Ideal.span ({1 - y} : Set O) = Ideal.span ({z - 1} : Set O)
    rw [show 1 - y = -(y - 1) by rw [neg_sub], Ideal.span_singleton_neg,
      Ideal.span_singleton_eq_span_singleton]
    exact associated_of_dvd_dvd hj' hi'
  have hEval : (p : O) = ∏ y ∈ primitiveRoots N O, (1 - y) := by
    have he := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hz)
    rw [eval_one_cyclotomic_prime_pow, eval_prod] at he
    simpa using he
  calc
    _ = pI (∏ y ∈ primitiveRoots N O, (1 - y)) := congrArg pI hEval
    _ = ∏ y ∈ primitiveRoots N O, pI (1 - y) := map_prod pI _ _
    _ = ∏ _y ∈ primitiveRoots N O, pI (z - 1) := Finset.prod_congr rfl hf
    _ = _ := by
      rw [Finset.prod_const, hz.card_primitiveRoots]
      rfl

theorem prime_mem_uniformizerCube433 (p : ℕ) [Fact p.Prime] (π : O) (n : ℕ)
    (hζ : IsPrimitiveRoot (π + 1) (p ^ (n + 1))) (hd : 3 ≤ (p ^ (n + 1)).totient) :
    (p : O) ∈ Ideal.span ({π} : Set O) ^ 3 := by
  have he := span_prime_of_primitive_primePower433 p (π + 1) n hζ
  rw [add_sub_cancel_right] at he
  apply Ideal.pow_le_pow_right hd
  rw [← he]
  exact Ideal.subset_span (Set.mem_singleton _)

#print axioms span_prime_of_primitive_primePower433
#print axioms prime_mem_uniformizerCube433

end LiftingAudit
