module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section


/-! Adjoining finitely many coset representatives to a topological
generating set of a subgroup gives a topological generating set of the
full group, as used in the compact cohomology presentation. -/

noncomputable section

namespace LiftingAudit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_finite_topological_generators_of_finite_index (H : Subgroup G)
    [Finite (G ⧸ H)] (s : Finset H)
    (hs : (Subgroup.closure (s : Set H)).topologicalClosure = ⊤) :
    ∃ t : Finset G, (Subgroup.closure (t : Set G)).topologicalClosure = ⊤ := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let t := s.image (fun h : H => h.val) ∪ Finset.univ.image (fun q : G ⧸ H => q.out)
  let N := (Subgroup.closure (t : Set G)).topologicalClosure
  have hclosed : IsClosed (N : Set G) := Subgroup.isClosed_topologicalClosure _
  have hN (x : G) (hx : x ∈ t) : x ∈ N :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have hsN : (Subgroup.closure (s : Set H)).topologicalClosure ≤ N.comap H.subtype := by
    apply Subgroup.topologicalClosure_minimal _ _ (hclosed.preimage continuous_subtype_val)
    apply (Subgroup.closure_le (N.comap H.subtype)).mpr
    intro x hx
    exact hN x.val (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have hHN (x : H) : x.val ∈ N := hsN (hs.symm ▸ Subgroup.mem_top x)
  refine ⟨t, top_unique fun x _ => ?_⟩
  let q : G ⧸ H := QuotientGroup.mk x
  have hq : q.out ∈ N :=
    hN q.out (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩))
  have hx : q.out⁻¹ * x ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  have h := N.mul_mem hq (hHN ⟨_, hx⟩)
  rwa [mul_inv_cancel_left] at h

#print axioms exists_finite_topological_generators_of_finite_index

end LiftingAudit
