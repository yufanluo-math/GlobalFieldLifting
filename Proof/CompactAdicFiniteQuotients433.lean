module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section


noncomputable section

open scoped Topology

namespace LiftingCharZero.PadicFixedDeterminant

/-- Finite actual adic quotients give finite uniform covers of the original
ring by ideal-power cosets. Completeness then gives compactness. -/
theorem compactSpace_of_complete_adic_finite_quotients433 {R : Type*}
    [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    (I : Ideal R) [IsAdicComplete I R] (hI : IsAdic I)
    (hFinite : ∀ n : ℕ, Finite (R ⧸ I ^ n)) : CompactSpace R := by
  let : CompleteSpace R := (hI.isAdicComplete_iff.mp (inferInstance : IsAdicComplete I R)).1
  have hBasis := hI.hasBasis_nhds_zero.comap (fun xy : R × R => xy.2 - xy.1)
  rw [← uniformity_eq_comap_nhds_zero R] at hBasis
  have hBounded : TotallyBounded (Set.univ : Set R) := by
    apply hBasis.totallyBounded_iff.mpr
    intro n _
    let q := Ideal.Quotient.mk (I ^ n)
    have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
    let s := Function.surjInv hq
    let : Finite (R ⧸ I ^ n) := hFinite n
    refine ⟨Set.range s, Set.finite_range s, ?_⟩
    intro x _
    refine Set.mem_iUnion.mpr ⟨s (q x), Set.mem_iUnion.mpr ⟨⟨q x, rfl⟩, ?_⟩⟩
    change s (q x) - x ∈ I ^ n
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I ^ n) (s (q x)) x).mp
      (Function.surjInv_eq hq (q x))
  exact ⟨hBounded.isCompact_of_isClosed isClosed_univ⟩

#print axioms compactSpace_of_complete_adic_finite_quotients433

end LiftingCharZero.PadicFixedDeterminant
