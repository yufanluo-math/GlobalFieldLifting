module

public import GroundTheory.ProfiniteCohomology.Factor
public import GroundTheory.ProfiniteCohomology.IsProPGroupSubgroupIffIsPGroupMap

@[expose] public section


/-! A locally constant function on a closed subgroup of a profinite
group extends to the ambient group without acquiring new values. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.ProfCoh Filter Topology
set_option maxRecDepth 6000
set_option maxHeartbeats 750000
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem extend_lc {H : Subgroup G} (closed : IsClosed (H : Set G))
    (b : H → A) (hb : IsLocallyConstant b) :
    ∃ f : G → A, IsLocallyConstant f ∧ (∀ x : H, f x.val = b x) ∧ Set.range f ⊆ Set.range b := by
  classical
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp closed.isCompact
  have lc : IsLocallyConstant (fun x : Fin 1 → H => b (x 0)) :=
    hb.comp_continuous (continuous_apply 0)
  obtain ⟨W,hW⟩ := exists_openNormalSubgroup_fin_of_isLocallyConstant lc
  obtain ⟨U,hU⟩ := exists_subgroupOf_le W
  let Q := G ⧸ (U : Subgroup G)
  let q : G → Q := QuotientGroup.mk
  have lq : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have e : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ U :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (U.toOpenSubgroup.isOpen.mem_nhds (by simp))
    filter_upwards [e] with h hh
    exact (QuotientGroup.eq.mpr hh).symm
  let s (r : Q) : H := if h : ∃ a : H, q a.val = r then h.choose else 1
  refine ⟨fun x => b (s (q x)),lq.comp (fun y => b (s y)),?_,?_⟩
  · intro x
    have he : ∃ a : H, q a.val = q x.val := ⟨x,rfl⟩
    have eq : q (s (q x.val)).val = q x.val := by
      unfold s
      rw [dif_pos he]
      exact he.choose_spec
    have mem : (s (q x.val)).val⁻¹ * x.val ∈ (U : Subgroup G) := QuotientGroup.eq.mp eq
    have mem' : ((s (q x.val))⁻¹ * x : H) ∈ (U : Subgroup G).subgroupOf H := mem
    exact hW (fun _ => s (q x.val)) (fun _ => x) (fun _ => hU mem')
  · rintro _ ⟨x,rfl⟩
    exact ⟨s (q x),rfl⟩

#print axioms extend_lc
end GlobalProof.FF.Brauer
end
