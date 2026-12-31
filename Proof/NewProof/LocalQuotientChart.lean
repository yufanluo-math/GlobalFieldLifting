module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalAnalyticBall
public import NewProof.LocalPull

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! An analytic chart may be given on a group with a common kernel.
Only density modulo that kernel is required. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology

variable {G β R E ι u : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {gen : β → G}

theorem dense_modulo (hd : (Subgroup.closure (Set.range gen ∪ (K : Set G))).topologicalClosure = ⊤)
    (N : Subgroup G) [N.Normal] (hn : K ≤ N) :
    (Subgroup.closure (Set.range (QuotientGroup.mk' N ∘ gen))).topologicalClosure = ⊤ := by
  let v := QuotientGroup.mk' N
  have hv : Continuous v := (QuotientGroup.isQuotientMap_mk N).continuous
  let L := Subgroup.closure (Set.range (v ∘ gen))
  have hle : Subgroup.closure (Set.range gen ∪ (K : Set G)) ≤ L.topologicalClosure.comap v := by
    apply (Subgroup.closure_le _).mpr
    rintro g (⟨i,rfl⟩|hg)
    · exact L.le_topologicalClosure (Subgroup.subset_closure ⟨i,rfl⟩)
    · change v g ∈ L.topologicalClosure
      rw [show v g = 1 from (QuotientGroup.eq_one_iff g).mpr (hn hg)]
      exact L.topologicalClosure.one_mem
  have hall := Subgroup.topologicalClosure_minimal _ hle
    (L.isClosed_topologicalClosure.preimage hv)
  rw [hd] at hall
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
  exact hall (Subgroup.mem_top g)

variable [CommRing R] [TopologicalSpace R] [Fintype ι] [DecidableEq ι]
  [Fintype β] [Fintype u] [NontriviallyNormedField E]
  {σ₀ σ : G →* GL ι R} {F : (u → E) → Coords β ι → E} {x : u → E} {j : R →+* E}

omit [IsTopologicalGroup G] [Fintype β] [Fintype u] in
theorem ParamAt.descend (hx : ParamAt j gen σ₀ F (fderiv E F) x σ)
    {N : Subgroup G} [N.Normal] (h₀ : N ≤ σ₀.ker) (h : N ≤ σ.ker) :
    ParamAt j (QuotientGroup.mk' N ∘ gen) (QuotientGroup.lift N σ₀ h₀)
      F (fderiv E F) x (QuotientGroup.lift N σ h) := by
  refine ⟨?_,?_,hx.value,hx.conjugations⟩
  · exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr hx.cont
  · intro g
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N g
    exact hx.det a

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalRing R]
  [IsUltrametricDist E] [CompleteSpace E] [ProperSpace E]
  {π : R} [IsAdicComplete (principalAdicIdeal π) R]

theorem analytic_modulo (h : IntegralBall j π) (had : IsAdic (principalAdicIdeal π))
    (hd : (Subgroup.closure (Set.range gen ∪ (K : Set G))).topologicalClosure = ⊤)
    (ha : AnalyticAt E F x) (hi : Function.Injective (fderiv E F x))
    (hc : ParamAt j gen σ₀ F (fderiv E F) x σ₀) (hk : K ≤ σ₀.ker)
    (hr : ∀ᶠ y in 𝓝 x, ∃ τ, ParamAt j gen σ₀ F (fderiv E F) y τ ∧ K ≤ τ.ker) (w : ℕ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d (Fintype.card u) σ₀) := by
  let N := Subgroup.normalClosure (K : Set G)
  have h₀ : N ≤ σ₀.ker := Subgroup.normalClosure_le_normal hk
  have hd' := dense_modulo hd N Subgroup.subset_normalClosure
  have hr' : ∀ᶠ y in 𝓝 x, ∃ τ,
      ParamAt j (QuotientGroup.mk' N ∘ gen) (QuotientGroup.lift N σ₀ h₀) F (fderiv E F) y τ := by
    filter_upwards [hr] with y hy
    obtain ⟨τ,hτ,hkτ⟩ := hy
    exact ⟨_,hτ.descend h₀ (Subgroup.normalClosure_le_normal hkτ)⟩
  obtain ⟨d,hw,_,_,U,_⟩ := analytic_ball h had hd' ha hi (hc.descend h₀ h₀) hr' w
  exact ⟨d,hw,⟨U.pull (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (QuotientGroup.isQuotientMap_mk N).continuous h.ne⟩⟩

end NewProof.Local
