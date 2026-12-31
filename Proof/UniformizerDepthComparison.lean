module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Ideal IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O]

/-- A perturbation modulo a strictly deeper uniformizer power preserves
the exact uniformizer depth of an element with a unit leading factor. -/
theorem exact_uniformizer_depth_of_perturbation {π x y u : O} {a e : ℕ}
    (hπ : π ∈ maximalIdeal O) (hu : IsUnit u) (hx : x = π ^ a * u)
    (hae : a < e) (hxy : y - x ∈ Ideal.span ({π ^ e} : Set O)) :
    ∃ v : O, IsUnit v ∧ y = π ^ a * v := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hxy
  let v := u + π ^ (e - a) * z
  have hπpos : 0 < e - a := Nat.sub_pos_of_lt hae
  have hzmax : π ^ (e - a) * z ∈ maximalIdeal O :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ (e - a) hπpos)
  have hv : IsUnit v := by
    refine Classical.byContradiction fun hn => ?_
    have hm : v ∈ maximalIdeal O := hn
    have hh : u ∈ maximalIdeal O := by
      simpa only [v, add_sub_cancel_right] using (maximalIdeal O).sub_mem hm hzmax
    exact hh hu
  refine ⟨v, hv, ?_⟩
  have he : π ^ e = π ^ a * π ^ (e - a) := by
    rw [← pow_add, Nat.add_sub_of_le hae.le]
  apply sub_eq_zero.mp
  rw [show y - π ^ a * v = (y - x) + (x - π ^ a * v) by ring, hz, hx, he]
  dsimp [v]
  ring

#print axioms exact_uniformizer_depth_of_perturbation

end LiftingCharZero.PadicFixedDeterminant
