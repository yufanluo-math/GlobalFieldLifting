module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section


open scoped Topology

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing

variable {R A : Type*} [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing A] [IsLocalRing A] [IsArtinianRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- A map from a maximal-ideal-adic ring preserving the maximal ideal
is continuous into the Artinian target. In particular the assertion holds
for the discrete Artin targets of the framed deformation functor. -/
theorem continuous_adic_to_Artin_of_ideal_map433 (f : R →+* A)
    (hR : IsAdic (maximalIdeal R))
    (hf : (maximalIdeal R).map f ≤ maximalIdeal A) : Continuous f := by
  have hnil : IsNilpotent (maximalIdeal A) := by
    rw [← IsLocalRing.ringJacobson_eq_maximalIdeal, ← Ideal.jacobson_bot]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨n, hn⟩ := hnil
  have hN : ((↑((maximalIdeal R) ^ n) : Set R)) ∈ 𝓝 (0 : R) :=
    hR.hasBasis_nhds_zero.mem_iff.mpr ⟨n, trivial, Set.Subset.rfl⟩
  have hmap : ((maximalIdeal R) ^ n).map f ≤ (⊥ : Ideal A) := by
    rw [Ideal.map_pow]
    exact (pow_le_pow_left' hf n).trans_eq hn
  apply continuous_of_continuousAt_zero f.toAddMonoidHom
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hN] with x hx
  rw [map_zero]
  exact Ideal.mem_bot.mp (hmap (Ideal.mem_map_of_mem f hx))

/-- On local Artin evaluations the given residue square already supplies
the maximal-ideal condition for continuity. -/
theorem continuous_adic_to_Artin_of_residue_square433 {k : Type*} [CommRing k]
    (f : R →+* A) (hR : IsAdic (maximalIdeal R))
    (rR : R →+* k) (rA : A →+* k)
    (hkerR : RingHom.ker rR = maximalIdeal R) (hkerA : RingHom.ker rA = maximalIdeal A)
    (hc : rA.comp f = rR) : Continuous f := by
  refine continuous_adic_to_Artin_of_ideal_map433 f hR (Ideal.map_le_iff_le_comap.mpr ?_)
  intro x hx
  rw [Ideal.mem_comap, ← hkerA, RingHom.mem_ker]
  change (rA.comp f) x = 0
  rw [hc]
  exact RingHom.mem_ker.mp (hkerR.symm ▸ hx)

#print axioms continuous_adic_to_Artin_of_residue_square433

end LiftingCharZero.PadicFixedDeterminant
