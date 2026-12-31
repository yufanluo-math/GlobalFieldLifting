module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic

@[expose] public section


noncomputable section
namespace LiftingAudit
open Filter Set
open scoped Topology
set_option Elab.async false
set_option linter.style.haveILetI false

/-- The adic topology on the given ring is compact when the ideal is
finitely generated, its quotient is finite, and the ring is adically
complete. The proof uses representatives in the given ring. -/
theorem aCompleteAdicRingWithFiniteResidueIsCompactInItsOriginalTopology433
    {R : Type*} [CommRing R] (J : Ideal R) (fg : J.FG) [Finite (R ⧸ J)]
    (h : IsAdicComplete J R) :
    letI : TopologicalSpace R := J.adicTopology
    CompactSpace R ∧ T2Space R := by
  classical
  letI : WithIdeal R := ⟨J⟩
  have adic : IsAdic J := rfl
  obtain ⟨complete, separated⟩ := adic.isAdicComplete_iff.mp h
  letI : CompleteSpace R := complete
  have total : TotallyBounded (Set.univ : Set R) := by
    rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero]
    intro U hU
    obtain ⟨n, -, hn⟩ := adic.hasBasis_nhds_zero.mem_iff.mp hU
    letI : Finite (R ⧸ J^n) := Ideal.finite_quotient_pow fg n
    let q := Ideal.Quotient.mk (J^n)
    let rep : R ⧸ J^n → R := fun a => Classical.choose (Ideal.Quotient.mk_surjective a)
    have reads (y : R ⧸ J^n) : q (rep y) = y := Classical.choose_spec (Ideal.Quotient.mk_surjective y)
    refine ⟨Set.range rep, Set.finite_range rep, ?_⟩
    intro x _
    apply Set.mem_iUnion.mpr
    refine ⟨rep (q x), Set.mem_iUnion.mpr ⟨⟨q x, rfl⟩, ?_⟩⟩
    have inIdeal : x - rep (q x) ∈ J^n := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (x - rep (q x)) = 0
      rw [map_sub, reads, sub_self]
    change x ∈ (fun y => rep (q x) + y) '' U
    exact ⟨x - rep (q x), hn inIdeal, by abel⟩
  exact ⟨⟨isCompact_iff_totallyBounded_isComplete.mpr ⟨total, isComplete_univ⟩⟩, separated⟩

#print axioms aCompleteAdicRingWithFiniteResidueIsCompactInItsOriginalTopology433
end LiftingAudit

namespace LiftingAudit
open Filter Set
open scoped Topology
set_option Elab.async false

/-- The original adic topology separates distinct points by translates of
powers of its defining ideal. -/
theorem anAdicHausdorffRingIsTotallyDisconnectedInItsOriginalTopology433
    {R : Type*} [CommRing R] (J : Ideal R)
    (separated : @T2Space R J.adicTopology) :
    @TotallyDisconnectedSpace R J.adicTopology := by
  let : WithIdeal R := ⟨J⟩
  let : T2Space R := separated
  have adic : IsAdic J := rfl
  have total : TotallySeparatedSpace R := by
    apply totallySeparatedSpace_iff_exists_isClopen.mpr
    intro x y different
    have avoids : ({y} : Set R)ᶜ ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simpa only [mem_compl_iff, mem_singleton_iff] using different)
    obtain ⟨n, -, hn⟩ := (adic.hasBasis_nhds x).mem_iff.mp avoids
    let V := (fun z : R => z - x) ⁻¹' (↑(J^n) : Set R)
    have clopen : IsClopen V :=
      (J.openAddSubgroup n).isClopen.preimage (continuous_id.sub continuous_const)
    refine ⟨V, clopen, ?_, ?_⟩
    · change x - x ∈ J^n
      rw [sub_self]
      exact Ideal.zero_mem _
    · intro hy
      have hsub : y - x ∈ J^n := hy
      have hmem : y ∈ (fun z => x + z) '' (↑(J^n) : Set R) := ⟨y - x, hsub, by abel⟩
      exact (hn hmem) rfl
  exact total.totallyDisconnectedSpace

#print axioms anAdicHausdorffRingIsTotallyDisconnectedInItsOriginalTopology433
end LiftingAudit
