module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactFiniteIndexGenerators

@[expose] public section


/-! The product and subgroup transport steps in the construction of
finite topological generating sets for the compact joint-image group. -/

noncomputable section

namespace LiftingAudit

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

omit [IsTopologicalGroup H] in
theorem maps_into_closedSubgroup_of_topological_generators (f : G →* H) (hf : Continuous f)
    (S : Set G) (hS : (Subgroup.closure S).topologicalClosure = ⊤)
    (D : Subgroup H) (hD : IsClosed (D : Set H)) (hmap : ∀ s ∈ S, f s ∈ D) (x : G) :
    f x ∈ D := by
  have hin : (Subgroup.closure S).topologicalClosure ≤ D.comap f :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hmap) (hD.preimage hf)
  exact hin (hS.symm ▸ Subgroup.mem_top x)

theorem exists_finite_product_topological_generators (s : Finset G) (t : Finset H)
    (hs : (Subgroup.closure (s : Set G)).topologicalClosure = ⊤)
    (ht : (Subgroup.closure (t : Set H)).topologicalClosure = ⊤) :
    ∃ u : Finset (G × H), (Subgroup.closure (u : Set (G × H))).topologicalClosure = ⊤ := by
  classical
  let f : G →* G × H := MonoidHom.inl G H
  let g : H →* G × H := MonoidHom.inr G H
  let u := s.image f ∪ t.image g
  let D := (Subgroup.closure (u : Set (G × H))).topologicalClosure
  have hD : IsClosed (D : Set (G × H)) := Subgroup.isClosed_topologicalClosure _
  have hf (x : G) : f x ∈ D := maps_into_closedSubgroup_of_topological_generators f
    (continuous_id.prodMk continuous_const) s hs D hD (by
      intro y hy
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))) x
  have hg (x : H) : g x ∈ D := maps_into_closedSubgroup_of_topological_generators g
    (continuous_const.prodMk continuous_id) t ht D hD (by
      intro y hy
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))) x
  refine ⟨u, top_unique fun x _ => ?_⟩
  have hx : f x.1 * g x.2 = x := by
    change (x.1 * 1, 1 * x.2) = x
    simp
  exact hx ▸ D.mul_mem (hf x.1) (hg x.2)

theorem exists_finite_topological_generators_of_continuous_surjective (f : G →* H)
    (hf : Continuous f) (hsurj : Function.Surjective f) (s : Finset G)
    (hs : (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) :
    ∃ t : Finset H, (Subgroup.closure (t : Set H)).topologicalClosure = ⊤ := by
  classical
  let t := s.image f
  let D := (Subgroup.closure (t : Set H)).topologicalClosure
  refine ⟨t, top_unique fun y _ => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  apply maps_into_closedSubgroup_of_topological_generators f hf s hs D
    (Subgroup.isClosed_topologicalClosure _)
  intro z hz
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Finset.mem_image.mpr ⟨z, hz, rfl⟩))

#print axioms exists_finite_product_topological_generators
#print axioms exists_finite_topological_generators_of_continuous_surjective

end LiftingAudit
