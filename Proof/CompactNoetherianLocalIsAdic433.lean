module
public import Mathlib

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Topology.Algebra.Ring.Compact

@[expose] public section


open Filter IsLocalRing
open scoped Topology

namespace LiftingCharZero.PadicFixedDeterminant

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- In a compact Hausdorff Noetherian local ring, the powers of its maximal
ideal give the neighborhood basis of the given topology. -/
theorem compactNoetherianLocal_isAdic433 [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] : IsAdic (maximalIdeal R) := by
  rw [isAdic_iff]
  refine ⟨isOpen_maximalIdeal_pow R, ?_⟩
  intro U hU
  let V (n : ℕ) : Set R := ↑(maximalIdeal R ^ n)
  have compact (n : ℕ) : IsCompact (V n) :=
    Ideal.isCompact_of_fg (IsNoetherian.noetherian (maximalIdeal R ^ n))
  refine exists_subset_nhds_of_isCompact' (V := V) ?_ compact (fun n => (compact n).isClosed) ?_
  · intro i j
    exact ⟨max i j, Ideal.pow_le_pow_right (le_max_left i j), Ideal.pow_le_pow_right (le_max_right i j)⟩
  · rw [mem_nhdsSet_iff_forall]
    intro x hx
    have hzero : x = 0 := (inferInstance : IsHausdorff (maximalIdeal R) R).haus x fun n => by
      have hn : x ∈ (maximalIdeal R ^ n : Ideal R) := Set.mem_iInter.mp hx n
      simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hn
    exact hzero.symm ▸ hU

/-- Compactness gives completeness for the same maximal-ideal topology. -/
theorem compactNoetherianLocal_isAdicComplete433 [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [CompactSpace R] [T2Space R] : IsAdicComplete (maximalIdeal R) R :=
  (compactNoetherianLocal_isAdic433 R).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

#print axioms compactNoetherianLocal_isAdic433
#print axioms compactNoetherianLocal_isAdicComplete433

end LiftingCharZero.PadicFixedDeterminant
