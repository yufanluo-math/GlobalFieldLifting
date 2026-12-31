module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalAnalyticFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 9.1. The one-centre version uses ordinary Fréchet derivatives.
For uniformity let the centres be a compact set in an ambient normed
space X and vary the coordinates in a fixed linear isometric copy of Eᵗ.
For X = Eᵘ × Eᵗ take the centres (p,0) and e the right inclusion.
The group and the chosen generators may depend on the centre. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology

variable {R E ι β u : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] [DecidableEq ι]
  [Fintype β] [Fintype u] [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
  {π : R} {j : R →+* E} [IsAdicComplete (principalAdicIdeal π) R]

theorem uniform_analytic_ball {X : Type} [NormedAddCommGroup X] [NormedSpace E X]
    [ProperSpace X] (h : IntegralBall j π) (had : IsAdic (principalAdicIdeal π))
    (e : (u → E) →ₗᵢ[E] X) {F : X → Coords β ι → E} {S : Set X} (hS : IsCompact S)
    (ha : ∀ p ∈ S, AnalyticAt E F p) (hi : ∀ p ∈ S, Function.Injective (along F e p))
    (w : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ d, w ≤ d ∧ ∀ p ∈ S, ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {gen : β → G} {σ₀ : G →* GL ι R},
    ∀ P : Parameters j gen σ₀ m (F ∘ slice e p) (along F e ∘ slice e p),
    ∃ s > 0, s ≤ m ∧ ∃ U : Family π w d (Fintype.card u) σ₀, U.members = P.members s := by
  obtain ⟨d,hd,hest⟩ := uniform_estimates h e hS ha hi w hm
  refine ⟨d,hd,?_⟩
  intro p hp G _ _ _ gen σ₀ P
  obtain ⟨s,hs,C,est⟩ := hest p hp
  exact ⟨s,est.radius,hs,(P.generatorFamily h hs est).family h.ne had,rfl⟩

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {gen : β → G} {σ₀ : G →* GL ι R} {F : (u → E) → Coords β ι → E} {x₀ : u → E}

theorem analytic_ball [ProperSpace E] (h : IntegralBall j π)
    (had : IsAdic (principalAdicIdeal π))
    (hd : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤)
    (ha : AnalyticAt E F x₀) (hi : Function.Injective (fderiv E F x₀))
    (hc : ParamAt j gen σ₀ F (fderiv E F) x₀ σ₀)
    (hr : ∀ᶠ x in 𝓝 x₀, ∃ σ, ParamAt j gen σ₀ F (fderiv E F) x σ) (w : ℕ) :
    ∃ d, w ≤ d ∧ ∃ s > 0, ∃ U : Family π w d (Fintype.card u) σ₀,
      U.members = {σ | ∃ x, ‖x-x₀‖ ≤ s ∧ ParamAt j gen σ₀ F (fderiv E F) x σ} := by
  obtain ⟨m,hm,hm'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hr
  let e : (u → E) →ₗᵢ[E] (u → E) := LinearIsometry.id
  have iffAt (x : u → E) (σ : G →* GL ι R) :
      ParamAt j gen σ₀ (F ∘ slice e x₀) (along F e ∘ slice e x₀) x σ ↔
      ParamAt j gen σ₀ F (fderiv E F) (x₀+x) σ := by
    constructor <;> intro h' <;> exact ⟨h'.cont,h'.det,h'.value,h'.conjugations⟩
  have P : Parameters j gen σ₀ m (F ∘ slice e x₀) (along F e ∘ slice e x₀) := by
    refine ⟨hd,?_,?_⟩
    · rwa [iffAt,add_zero]
    · intro x hx
      simp only [iffAt]
      exact hm' (show x₀+x ∈ Metric.closedBall x₀ m by
        rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  obtain ⟨d,hd',hu⟩ := uniform_analytic_ball h had e (isCompact_singleton (x := x₀))
    (F := F) (by rintro p rfl; exact ha) (by rintro p rfl; exact hi) w hm
  obtain ⟨s,hs,_,U,hU⟩ := hu x₀ rfl P
  refine ⟨d,hd',s,hs,U,hU.trans ?_⟩
  ext σ
  simp only [Parameters.members, Set.mem_ofPred_eq, iffAt]
  constructor
  · rintro ⟨x,hx,hσ⟩
    exact ⟨x₀+x,by rwa [add_sub_cancel_left],hσ⟩
  · rintro ⟨x,hx,hσ⟩
    exact ⟨x-x₀,hx,by rwa [add_sub_cancel]⟩

#print axioms uniform_analytic_ball
#print axioms analytic_ball

end NewProof.Local
