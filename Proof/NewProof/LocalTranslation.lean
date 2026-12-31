module

public import NewProof.LocalRelative
public import NewProof.LocalTaylor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Analytic translations in fixed linear directions. The ambient space
may include additional parameters which need not move. The estimates
refer only to tuples of matrix entries. -/
noncomputable section
namespace NewProof.Local
open Filter Topology Metric

variable {E X Y u R : Type} [NontriviallyNormedField E] [Fintype u]
  [NormedAddCommGroup X] [NormedSpace E X] [NormedAddCommGroup Y] [NormedSpace E Y]

/-- A prescribed displacement in the tangent space is achieved modulo
the required relative error, inside the same parameter ball. -/
def Translates (q : E) (a r : ℕ) (s C : ℝ) (F : (u → E) → Y)
    (D : (u → E) → (u → E) →L[E] Y) : Prop :=
  ∀ x, ‖x‖ ≤ s → ∀ v, ‖v‖ ≤ C →
    ‖x + q^a • v‖ ≤ s ∧ ‖F (x + q^a • v) - F x - q^a • D x v‖ ≤ ‖q‖^(a+r)

structure Estimates (q : E) (w d : ℕ) (s C : ℝ) (F : (u → E) → Y)
    (D : (u → E) → (u → E) →L[E] Y) : Prop where
  deep : w ≤ d
  radius : 0 < s
  factor : 0 < C
  lower : ∀ x, ‖x‖ ≤ s → ∀ v, ‖v‖ ≤ C * ‖D x v‖
  values : ∀ x, ‖x‖ ≤ s → ∀ y, ‖y‖ ≤ s → ‖F x - F y‖ ≤ ‖q‖^w
  directions : ∀ x, ‖x‖ ≤ s → ∀ y, ‖y‖ ≤ s → ‖D x - D y‖ * C ≤ ‖q‖^w
  correct : ∀ a, d ≤ a → Translates q a w s C F D
  approximate : ∀ r, ∃ a, r ≤ a ∧ Translates q a r s C F D

theorem Estimates.weaken {q : E} {w d d' : ℕ} {s C : ℝ} {F : (u → E) → Y}
    {D : (u → E) → (u → E) →L[E] Y} (h : Estimates q w d s C F D) (hd : d ≤ d') :
    Estimates q w d' s C F D :=
  { h with deep := h.deep.trans hd, correct := fun a ha => h.correct a (hd.trans ha) }

def slice (e : (u → E) →ₗᵢ[E] X) (p : X) (x : u → E) := p + e x

def along (F : X → Y) (e : (u → E) →ₗᵢ[E] X) (x : X) :=
  (fderiv E F x).comp e.toContinuousLinearMap

variable [CommRing R] [IsUltrametricDist E] [CompleteSpace Y]
  {π : R} {j : R →+* E} {F : X → Y} {s C : ℝ}

theorem translates_atTop (h : IntegralBall j π) (e : (u → E) →ₗᵢ[E] X)
    {T : Set X} (ht : IsCompact T) (ha : ∀ x ∈ T, AnalyticAt E F x)
    (hs : 0 < s) (_hc : 0 < C) (r : ℕ) :
    ∀ᶠ a : ℕ in atTop, ∀ p : X, (∀ x, ‖x‖ ≤ s → slice e p x ∈ T) →
      Translates (j π) a r s C (F ∘ slice e p) (along F e ∘ slice e p) := by
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (h.positive r) C
  obtain ⟨δ,hδ,hTaylor⟩ := uniform_taylor ht ha hε
  filter_upwards [h.eventually_small hs C, h.eventually_small hδ C] with a has had
  intro p hp x hx v hv
  let t := (j π)^a • v
  have ht' : ‖t‖ ≤ ‖j π‖^a * C := by
    rw [show t = _ from rfl, norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_left hv (h.positive a).le
  refine ⟨(pi_ultra x t).trans (max_le hx (ht'.trans has.le)),?_⟩
  have hm : slice e p (x+t) - slice e p x = e t := by
    rw [slice, slice, map_add, ← add_assoc, add_sub_cancel_left]
  have he := hTaylor _ (hp x hx) (slice e p (x+t)) (by
    rw [hm, e.norm_map]
    exact lt_of_le_of_lt ht' had)
  rw [hm, e.norm_map, show e t = (j π)^a • e v from map_smul e _ _, map_smul] at he
  refine he.trans ((mul_le_mul_of_nonneg_left ht' hε.le).trans ?_)
  rw [pow_add, mul_comm ε, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsmall.le (h.positive a).le

end NewProof.Local
