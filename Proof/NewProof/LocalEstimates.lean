module

public import NewProof.LocalTranslation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The depth is uniform on a compact set of centres. The linear
directions are fixed and the ambient compact set need not be a ball.
Neither the group nor its relations appear in these estimates. -/
noncomputable section
namespace NewProof.Local
open Filter Topology Metric

variable {E X Y u R : Type} [NontriviallyNormedField E] [Fintype u]
  [NormedAddCommGroup X] [NormedSpace E X] [NormedAddCommGroup Y] [NormedSpace E Y]
  [CommRing R] [IsUltrametricDist E] [CompleteSpace E] [CompleteSpace Y]
  [FiniteDimensional E Y] [ProperSpace X]
  {π : R} {j : R →+* E} {F : X → Y} {p₀ : X} {m : ℝ}

def OnSlice (q : E) (w d : ℕ) (m : ℝ) (F : X → Y) (e : (u → E) →ₗᵢ[E] X) (p : X) : Prop :=
  ∃ s ≤ m, ∃ C, Estimates q w d s C (F ∘ slice e p) (along F e ∘ slice e p)

theorem nearby_estimates (h : IntegralBall j π) (e : (u → E) →ₗᵢ[E] X)
    (ha : AnalyticAt E F p₀) (hi : Function.Injective (along F e p₀))
    (w : ℕ) (hm : 0 < m) :
    ∃ d, w ≤ d ∧ ∀ᶠ p in 𝓝 p₀, OnSlice (j π) w d m F e p := by
  have hd : ContinuousAt (along F e) p₀ :=
    ha.fderiv.continuousAt.clm_comp continuousAt_const
  obtain ⟨C,hC,hlower⟩ := local_lower_bound hd hi
  have hpos := half_pos (h.positive w)
  have hf : ∀ᶠ x in 𝓝 p₀, ‖F x - F p₀‖ < ‖j π‖^w / 2 :=
    (ha.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
      (by simpa using hpos)
  have hg : ∀ᶠ x in 𝓝 p₀, ‖along F e x - along F e p₀‖ * C < ‖j π‖^w / 2 :=
    ((hd.sub continuousAt_const).norm.mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa using hpos)
  obtain ⟨ρ,hρ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem ha.eventually_analyticAt (inter_mem hlower (inter_mem hf hg)))
  let s := min m (ρ / 2)
  have hs : 0 < s := lt_min hm (half_pos hρ)
  let T := closedBall p₀ ρ
  have hT : IsCompact T := ProperSpace.isCompact_closedBall _ _
  have hshift (r : ℕ) := translates_atTop h e hT (F := F)
    (fun _ hx => (hball hx).1) hs hC r
  obtain ⟨d,hd⟩ := eventually_atTop.mp ((eventually_ge_atTop w).and (hshift w))
  refine ⟨d,(hd d le_rfl).1,?_⟩
  filter_upwards [ball_mem_nhds p₀ (half_pos hρ)] with p hp
  have hmem (x : u → E) (hx : ‖x‖ ≤ s) : slice e p x ∈ T := by
    apply mem_closedBall.mpr
    rw [dist_eq_norm, slice, add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [← dist_eq_norm, e.norm_map]
    exact (add_le_add (mem_ball.mp hp).le (hx.trans (min_le_right _ _))).trans
      (add_halves ρ).le
  refine ⟨s,min_le_left _ _,C,⟨(hd d le_rfl).1,hs,hC,
    fun x hx => (hball (hmem x hx)).2.1, ?_, ?_,
    fun a ha' => (hd a ha').2 p hmem,?_⟩⟩
  · intro x hx y hy
    have h₁ := (hball (hmem x hx)).2.2.1
    have h₂ := (hball (hmem y hy)).2.2.1
    have H := (norm_sub_le _ _).trans (add_le_add (le_of_lt h₁) (le_of_lt h₂))
    rw [sub_sub_sub_cancel_right, add_halves] at H
    exact H
  · intro x hx y hy
    have h₁ : ‖along F e (slice e p x) - along F e p₀‖ * C < ‖j π‖^w / 2 := (hball (hmem x hx)).2.2.2
    have h₂ : ‖along F e (slice e p y) - along F e p₀‖ * C < ‖j π‖^w / 2 := (hball (hmem y hy)).2.2.2
    have H := add_le_add (le_of_lt h₁) (le_of_lt h₂)
    rw [← add_mul, add_halves] at H
    have H' := (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hC.le).trans H
    rw [sub_sub_sub_cancel_right] at H'
    exact H'
  · intro r
    obtain ⟨a,ha',ha''⟩ := ((eventually_ge_atTop r).and (hshift r)).exists
    exact ⟨a,ha',ha'' p hmem⟩

theorem uniform_estimates (h : IntegralBall j π) (e : (u → E) →ₗᵢ[E] X)
    {S : Set X} (hS : IsCompact S) (ha : ∀ p ∈ S, AnalyticAt E F p)
    (hi : ∀ p ∈ S, Function.Injective (along F e p)) (w : ℕ) (hm : 0 < m) :
    ∃ d, w ≤ d ∧ ∀ p ∈ S, OnSlice (j π) w d m F e p := by
  classical
  choose d _ hd using fun p : S =>
    nearby_estimates h e (ha p p.property) (hi p p.property) w hm
  choose U hU ho hp using fun p : S => _root_.mem_nhds_iff.mp (hd p)
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U ho
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hp _⟩)
  refine ⟨max w (t.sup d),le_max_left _ _,?_⟩
  intro x hx
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hpt,hx'⟩ := Set.mem_iUnion.mp hp
  obtain ⟨s,hs,C,hc⟩ := hU p hx'
  exact ⟨s,hs,C,hc.weaken ((Finset.le_sup hpt).trans (le_max_right _ _))⟩

end NewProof.Local
