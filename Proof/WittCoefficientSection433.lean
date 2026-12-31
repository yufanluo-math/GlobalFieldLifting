module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section


noncomputable section

open Filter
open scoped Topology

namespace LiftingCharZero.PadicFixedDeterminant

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "P" => Ideal.span ({(p : W)} : Set W)
local notation "res" => (WittVector.constantCoeff : W →+* k)

/-- The coefficient section for a truncation that kills `p` uses the
actual residue homomorphism of the Witt ring. -/
theorem actual_witt_coefficient_section433 {O : Type*} [CommRing O]
    (inc : W →+* O) (I : Ideal O) (hp : (p : O) ∈ I) :
    ∃ sec : k →+* (O ⧸ I), (Ideal.Quotient.mk I).comp inc = sec.comp res := by
  let red := (Ideal.Quotient.mk I).comp inc
  have hp' : P ≤ RingHom.ker red := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    apply RingHom.mem_ker.mpr
    change Ideal.Quotient.mk I (inc (p : W)) = 0
    rw [map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let q := WittVector.quotientPEquiv (p := p) (k := k)
  let L := Ideal.Quotient.lift P red fun x hx => RingHom.mem_ker.mp (hp' hx)
  refine ⟨L.comp q.symm.toRingHom, ?_⟩
  apply RingHom.ext
  intro x
  change red x = L (q.symm (res x))
  rw [show q.symm (res x) = Ideal.Quotient.mk P x by
    apply q.injective
    rw [q.apply_symm_apply]
    rfl]
  rfl

/-- The actual zeroth-coefficient residue homomorphism is continuous
for the `p`-adic topology on the Witt ring and discrete residue topology. -/
theorem actual_witt_residue_continuous433
    [TopologicalSpace W] [IsTopologicalRing W] [TopologicalSpace k] [DiscreteTopology k]
    (hW : IsAdic P) : Continuous res := by
  apply continuous_of_continuousAt_zero (res).toAddMonoidHom
  apply tendsto_nhds_of_eventually_eq
  have hn : (P : Set W) ∈ 𝓝 (0 : W) := by
    have h := ((isAdic_iff.mp hW).1 1).mem_nhds (P ^ 1).zero_mem
    simpa only [pow_one] using h
  filter_upwards [hn] with x hx
  change res x = res 0
  rw [map_zero]
  exact RingHom.mem_ker.mp ((WittVector.ker_constantCoeff (p := p) (k := k)).symm ▸ hx)

#print axioms actual_witt_coefficient_section433
#print axioms actual_witt_residue_continuous433

end LiftingCharZero.PadicFixedDeterminant
