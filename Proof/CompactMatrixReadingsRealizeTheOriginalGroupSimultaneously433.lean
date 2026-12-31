module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


namespace LiftingCharZero.PadicFixedDeterminant

open Matrix Topology

/-- Actual invertible matrices over a compact Hausdorff coefficient ring
form a compact group in the topology recording the matrix and its inverse. -/
theorem compactSpace_generalLinearGroup433 {P ι : Type*} [CommRing P]
    [Fintype ι] [DecidableEq ι] [TopologicalSpace P] [IsTopologicalRing P]
    [CompactSpace P] [T2Space P] : CompactSpace (GL ι P) := by
  let : CompactSpace (Matrix ι ι P) := inferInstanceAs (CompactSpace (ι → ι → P))
  exact (Units.isClosedEmbedding_embedProduct (α := Matrix ι ι P)).compactSpace

variable {G U J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group U] [TopologicalSpace U] [CompactSpace U]
  {H : J → Type*} [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] [∀ j, T2Space (H j)]

/-- The image of all simultaneous readings of a compact matrix group
contains the original group action once it contains the chosen generators
and the original common kernel acts trivially. -/
theorem compactReadings_realizeOriginalGroup433
    (read : ∀ j, U →* H j) (cr : ∀ j, Continuous (read j))
    (ρ : ∀ j, G →* H j) (cρ : ∀ j, Continuous (ρ j))
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (atT : ∀ g ∈ T, ∃ u : U, ∀ j, read j u = ρ j g)
    (atK : ∀ g ∈ K, ∀ j, ρ j g = 1) :
    ∀ g : G, ∃ u : U, ∀ j, read j u = ρ j g := by
  let readAll : U →* (∀ j, H j) := MonoidHom.pi read
  let ρAll : G →* (∀ j, H j) := MonoidHom.pi ρ
  have cRead : Continuous readAll := continuous_pi cr
  have cρAll : Continuous ρAll := continuous_pi cρ
  let Q := readAll.range.comap ρAll
  have hC : IsClosed (Q : Set G) := (isCompact_range cRead).isClosed.preimage cρAll
  have hgen : (T : Set G) ∪ (K : Set G) ⊆ Q := by
    intro g hg
    rcases hg with ht | hk
    · obtain ⟨u, hu⟩ := atT g ht
      exact ⟨u, funext hu⟩
    · refine ⟨1, ?_⟩
      funext j
      exact (map_one (read j)).trans (atK g hk j).symm
  have hQ : (⊤ : Subgroup G) ≤ Q :=
    dense ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hgen) hC
  intro g
  obtain ⟨u, hu⟩ := hQ (show g ∈ (⊤ : Subgroup G) from trivial)
  exact ⟨u, congrFun hu⟩

#print axioms compactSpace_generalLinearGroup433
#print axioms compactReadings_realizeOriginalGroup433

end LiftingCharZero.PadicFixedDeterminant
