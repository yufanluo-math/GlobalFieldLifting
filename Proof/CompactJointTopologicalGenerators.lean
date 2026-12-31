module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactMatrixFiniteLevel
public import CompactProductGenerators

@[expose] public section


/-! Finite topological generating sets for the two parts of the open
level subgroup give one for the full actual compact joint-image group. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {O k A X Y ι : Type*} [CommRing O] [CommRing k] [CommRing A]
  [Group X] [Group Y] [Fintype ι] [DecidableEq ι]
  (red : O →+* k) (δ : X →* Oˣ) (J : Subgroup (GL ι k × X))
  (level : O →+* A) (external : X →* Y)
  (small : A →+* k) (hred : red = small.comp level) (hδ : external.ker ≤ δ.ker)
  [TopologicalSpace O] [IsTopologicalRing O] [TopologicalSpace X] [IsTopologicalGroup X]

local notation "Γ" => compactMatrixPullback red δ J
local notation "N" => compactMatrixProjectedKernel red δ J level external
local notation "B" => compactDetOneCongruence (ι := ι) level
local notation "U" => compactExternalKernel J external

include hred hδ in
omit [IsTopologicalRing O] [IsTopologicalGroup X] in
theorem compactMatrixProjectedKernel_equiv_symm_continuous :
    Continuous (compactMatrixProjectedKernel_equiv red δ J level external small hred hδ).symm := by
  apply continuous_induced_rng.mpr
  apply continuous_induced_rng.mpr
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

include hred hδ in
theorem exists_finite_topological_generators_of_compactMatrixKernel
    [Finite (GL ι A)] [Finite Y] (s : Finset B) (t : Finset U)
    (hs : (Subgroup.closure (s : Set B)).topologicalClosure = ⊤)
    (ht : (Subgroup.closure (t : Set U)).topologicalClosure = ⊤) :
    ∃ I : Finset Γ, (Subgroup.closure (I : Set Γ)).topologicalClosure = ⊤ := by
  let E := compactMatrixProjectedKernel_equiv red δ J level external small hred hδ
  have hE := compactMatrixProjectedKernel_equiv_symm_continuous red δ J level external small hred hδ
  obtain ⟨u, hu⟩ := exists_finite_product_topological_generators s t hs ht
  obtain ⟨v, hv⟩ := exists_finite_topological_generators_of_continuous_surjective E.symm.toMonoidHom
    hE E.symm.surjective u hu
  let : Finite ((Γ) ⧸ N) := compactMatrixProjectedKernel_finiteIndex red δ J level external
  exact exists_finite_topological_generators_of_finite_index N v hv

#print axioms exists_finite_topological_generators_of_compactMatrixKernel

end LiftingAudit
