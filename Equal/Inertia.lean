module
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Tactic.LinearCombination
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section
namespace EqualLift
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- A root of an integral Artin–Schreier equation stays integral. -/
theorem integral_as (w : ValuationSubring L) (x : L) (h : x ^ p - x ∈ w) : x ∈ w := by
  rcases w.mem_or_inv_mem x with h' | hi
  · exact h'
  by_cases hx : x = 0
  · rw [hx]; exact w.zero_mem
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  rw [hn, Nat.add_comm 2 n, pow_succ, pow_succ] at h
  have eq : (x ^ n * x * x - x) * (x⁻¹ ^ n * x⁻¹) + x⁻¹ ^ n = x := by
    rw [sub_mul, mul_mul_mul_comm (x ^ n * x) x, mul_inv_cancel₀ hx, mul_one,
      mul_right_comm (x ^ n) x, ← mul_pow, mul_inv_cancel₀ hx, one_pow, one_mul,
      mul_left_comm x, mul_inv_cancel₀ hx, mul_one, sub_add_cancel]
  have hm := w.add_mem (w.mul_mem h (w.mul_mem (w.pow_mem hi n) hi)) (w.pow_mem hi n)
  rwa [eq] at hm

/-- Inertia cannot permute the distinct roots over an integral fixed coefficient. -/
theorem fixed_as (w : ValuationSubring L) (g : w.decompositionSubgroup K)
    (hg : g ∈ w.inertiaSubgroup K) (x : L) (h : x ^ p - x ∈ w)
    (hf : g.val (x ^ p - x) = x ^ p - x) : g.val x = x := by
  have hx := integral_as w x h
  let a : w := ⟨x,hx⟩
  have he : residue w (g • a) = residue w a := by
    rw [ResidueField.residue_smul]
    change MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w) g = 1 at hg
    exact DFunLike.congr_fun hg (residue w a)
  let z := g • a - a
  have hz : (z : L) ^ p = (z : L) := by
    change (g.val x - x) ^ p = g.val x - x
    rw [map_sub, map_pow] at hf
    rw [show (g.val x - x) ^ p = (g.val x) ^ p - x ^ p from map_sub (frobenius L p) _ _]
    linear_combination hf
  by_contra hne
  have nz : (z : L) ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hp.out.two_le
  rw [hn, Nat.add_comm 2 n, pow_succ, pow_succ] at hz
  have u : IsUnit z := by
    apply IsUnit.of_mul_eq_one (z ^ n)
    apply Subtype.ext
    change (z : L) * ((z ^ n : w) : L) = 1
    rw [SubringClass.coe_pow, mul_comm]
    exact mul_right_cancel₀ nz (hz.trans (one_mul _).symm)
  exact (residue_ne_zero_iff_isUnit _).mpr u (by unfold z; rw [map_sub,he,sub_self])

#print axioms integral_as
#print axioms fixed_as
end EqualLift
