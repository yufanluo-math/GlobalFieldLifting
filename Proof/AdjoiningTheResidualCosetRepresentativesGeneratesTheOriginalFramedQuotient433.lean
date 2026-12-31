module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import TheWholeOriginalFramedGroupIsStationaryWhenItsGeneratorMatricesAreStationary433
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

noncomputable section
namespace LiftingAudit
set_option Elab.async false
set_option maxHeartbeats 750000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    [H.Normal] [Finite (G ⧸ H)] (K : Subgroup H)
/-- Finite residual coset representatives together with the chosen
generators in the open kernel generate the full framed quotient. -/
theorem adjoiningTheResidualCosetRepresentativesGeneratesTheOriginalFramedQuotient433
    (S:Finset H) (gen : (Subgroup.closure ((S:Set H) ∪ (K:Set H))).topologicalClosure=⊤) :
    ∃ T:Finset G, (Subgroup.closure ((T:Set G) ∪ ((K.map H.subtype):Set G))).topologicalClosure=⊤ := by
  classical
  let q := QuotientGroup.mk' H
  choose rep eqr using QuotientGroup.mk'_surjective H
  let T := (S.image H.subtype) ∪ (Set.finite_range rep).toFinset
  let D := (Subgroup.closure ((T:Set G) ∪ ((K.map H.subtype):Set G))).topologicalClosure
  have before : (T:Set G) ∪ ((K.map H.subtype):Set G) ⊆ D :=
    fun x hx => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  have hclosed : IsClosed ((D.comap H.subtype):Set H) :=
    (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hsub : Subgroup.closure ((S:Set H) ∪ (K:Set H)) ≤ D.comap H.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro y (inS|inK)
    · exact before (Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,inS,rfl⟩)))
    · exact before (Or.inr ⟨y,inK,rfl⟩)
  have allH : (⊤ : Subgroup H) ≤ D.comap H.subtype :=
    gen ▸ Subgroup.topologicalClosure_minimal _ hsub hclosed
  refine ⟨T,eq_top_iff.mpr ?_⟩
  intro g _
  have hit : rep (q g) ∈ D := before (Or.inl (Finset.mem_union_right _
    ((Set.finite_range rep).mem_toFinset.mpr ⟨q g,rfl⟩)))
  have kernel : (rep (q g))⁻¹*g ∈ H := by
    apply (Iff.of_eq (congrArg (fun N : Subgroup G => (rep (q g))⁻¹*g∈N) (QuotientGroup.ker_mk' H))).mp
    change q ((rep (q g))⁻¹*g)=1
    rw [map_mul,map_inv,eqr,inv_mul_cancel]
  have diff : (rep (q g))⁻¹*g ∈ D := allH (show (⟨_,kernel⟩:H)∈(⊤:Subgroup H) from trivial)
  simpa only [mul_inv_cancel_left] using D.mul_mem hit diff
#print axioms adjoiningTheResidualCosetRepresentativesGeneratesTheOriginalFramedQuotient433
end LiftingAudit
