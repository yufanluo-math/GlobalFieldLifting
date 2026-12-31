module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GeneratorValuesOfAnIntegralFamilyDetermineTheActualBufferedWindowOnTheWholeLocalGroup433

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 400000
variable {G C J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group C]
/-- For the finite reduction of two framed representations, agreement at
the generators of the framed quotient and on its kernel implies equality
at every element of the original local Galois group. -/
theorem theWholeOriginalFramedGroupIsStationaryWhenItsGeneratorMatricesAreStationary433
    (P Q : G →* C) (cP : IsLocallyConstant P) (cQ : IsLocallyConstant Q)
    (K : Subgroup G) (gen : J → G) (dense : (Subgroup.closure (Set.range gen ∪ (K : Set G))).topologicalClosure=⊤)
    (kernel : ∀ g∈K, P g=Q g) (atGenerators : ∀ j, P (gen j)=Q (gen j)) : P=Q := by
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  have cl : IsClosed ((P.eqLocus Q) : Set G) := isClosed_eq cP.continuous cQ.continuous
  have sub : Set.range gen ∪ (K : Set G) ⊆ P.eqLocus Q := by
    rintro g (⟨j,rfl⟩|hg)
    · exact atGenerators j
    · exact kernel g hg
  have all : (⊤ : Subgroup G) ≤ P.eqLocus Q := dense ▸ Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).mpr sub) cl
  exact MonoidHom.ext (fun x => all (show x∈(⊤ : Subgroup G) from trivial))
#print axioms theWholeOriginalFramedGroupIsStationaryWhenItsGeneratorMatricesAreStationary433
end LiftingAudit
