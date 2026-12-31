module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section


open scoped Topology

namespace LiftingCharZero.PadicFixedDeterminant

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The two adic topologies used in finite coefficient base change agree
when the maximal ideal is nilpotent modulo the extended old ideal. -/
theorem isAdic_of_cofinal_coefficient_ideals433 {I J : Ideal R} (hI : IsAdic I)
    (hIJ : I ≤ J) {e : ℕ} (hJI : J ^ e ≤ I) : IsAdic J := by
  apply IsTopologicalAddGroup.ext
  · exact IsTopologicalRing.to_topologicalAddGroup
  · exact (RingSubgroupsBasis.toRingFilterBasis _).toAddGroupFilterBasis.isTopologicalAddGroup
  · ext U
    rw [hI.hasBasis_nhds_zero.mem_iff, J.hasBasis_nhds_zero_adic.mem_iff]
    constructor
    · rintro ⟨n, -, hn⟩
      have hpow : J ^ (e * n) ≤ I ^ n := by
        rw [pow_mul]
        exact pow_le_pow_left' hJI n
      exact ⟨e * n, trivial, Set.Subset.trans hpow hn⟩
    · rintro ⟨n, -, hn⟩
      have hpow : I ^ n ≤ J ^ n := pow_le_pow_left' hIJ n
      exact ⟨n, trivial, Set.Subset.trans hpow hn⟩

#print axioms isAdic_of_cofinal_coefficient_ideals433

end LiftingCharZero.PadicFixedDeterminant
