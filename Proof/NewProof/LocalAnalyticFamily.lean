module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalEstimates
public import NewProof.LocalRealize

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Realizing analytic balls of prescribed determinant. We apply
the uniform estimate in raw matrix entries and then translate on
the right. A parameter need not be uniquely recoverable from a tuple. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι β E u : Type} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  [Fintype u] [Fintype β] [NontriviallyNormedField E]
  {j : R →+* E} {π : R} {σ₀ σ τ : G →* GL ι R} {gen : β → G}
  {F : (u → E) → Coords β ι → E}
  {D : (u → E) → (u → E) →L[E] (Coords β ι → E)}
  {s C m : ℝ} {w d a r : ℕ}

def values (gen : β → G) (σ : G →* GL ι R) : Cochain β ι R := fun i => (σ (gen i)).val

theorem correctsOn_of_entries (h : IntegralBall j π) {z : Cochain β ι R}
    (hc : ‖entriesOf j (values gen τ) - entriesOf j (values gen σ) -
      (j π)^a • entriesOf j ((rightTriv (σ ∘ gen)).symm z)‖ ≤ ‖j π‖^(a+r)) :
    CorrectsOn π a r gen z σ τ := by
  have he : modCochain π (a+r) (values gen τ) =
      modCochain π (a+r) (values gen σ + π^a • (rightTriv (σ ∘ gen)).symm z) :=
    h.entries_congr (by rw [entriesOf_add, entriesOf_smul, map_pow, ← sub_sub]; exact hc)
  intro i
  have hm := congrFun he i
  let f := (principalAdicMk π (a+r)).mapMatrix (m := ι)
  change f (τ (gen i)).val = f ((σ (gen i)).val + π^a • (z i * (σ (gen i)).val)) at hm
  change f ((τ (gen i)).val * (σ (gen i))⁻¹.val) = f _
  rw [map_mul, hm, ← map_mul, add_mul, Matrix.smul_mul, mul_assoc,
    show (σ (gen i)).val * (σ (gen i))⁻¹.val = 1 from (σ (gen i)).val_inv, mul_one]

variable [TopologicalSpace R] [TopologicalSpace G]

structure ParamAt (j : R →+* E) (gen : β → G) (σ₀ : G →* GL ι R)
    (F : (u → E) → Coords β ι → E) (D : (u → E) → (u → E) →L[E] (Coords β ι → E))
    (x : u → E) (σ : G →* GL ι R) : Prop where
  cont : Continuous σ
  det : ∀ g, GeneralLinearGroup.det (σ g) = GeneralLinearGroup.det (σ₀ g)
  value : F x = entriesOf j (values gen σ)
  conjugations : Conjugations j (σ ∘ gen) (D x)

variable [IsTopologicalGroup G]

structure Parameters (j : R →+* E) (gen : β → G) (σ₀ : G →* GL ι R) (m : ℝ)
    (F : (u → E) → Coords β ι → E) (D : (u → E) → (u → E) →L[E] (Coords β ι → E)) : Prop where
  dense : (Subgroup.closure (Set.range gen)).topologicalClosure = ⊤
  center : ParamAt j gen σ₀ F D 0 σ₀
  realize : ∀ x, ‖x‖ ≤ m → ∃ σ, ParamAt j gen σ₀ F D x σ

namespace Parameters
variable (P : Parameters j gen σ₀ m F D)

def members (_P : Parameters j gen σ₀ m F D) (s : ℝ) : Set (G →* GL ι R) :=
  {σ | ∃ x, ‖x‖ ≤ s ∧ ParamAt j gen σ₀ F D x σ}

def point (h : σ ∈ P.members s) : u → E := h.choose

omit [Fintype β] in
theorem small (h : σ ∈ P.members s) : ‖P.point h‖ ≤ s := h.choose_spec.1

omit [Fintype β] in
theorem at_point (h : σ ∈ P.members s) : ParamAt j gen σ₀ F D (P.point h) σ := h.choose_spec.2

omit [Fintype β] in
theorem central (hs : 0 < s) : σ₀ ∈ P.members s :=
  ⟨0,by simpa using hs.le,P.center⟩

variable (h : IntegralBall j π) (hm : s ≤ m) (est : Estimates (j π) w d s C F D)

include h est in
theorem congr (hs : σ ∈ P.members s) (ht : τ ∈ P.members s) (hr : r ≤ w)
    (i : β) : GeneralLinearGroup.map (principalAdicMk π r) (σ (gen i)) =
      GeneralLinearGroup.map (principalAdicMk π r) (τ (gen i)) := by
  have hx := est.values _ (P.small hs) _ (P.small ht)
  rw [(P.at_point hs).value, (P.at_point ht).value] at hx
  exact values_congr (A := σ ∘ gen) (A' := τ ∘ gen) h
    (hx.trans (pow_le_pow_of_le_one (norm_nonneg _) h.small.le hr)) i

include h hm est in
theorem translate (hs : σ ∈ P.members s) (hr : r ≤ w)
    (ha : Translates (j π) a w s C F D) {z : Cochain β ι R}
    (hz : z ∈ relative j (σ ∘ gen) (D (P.point hs))) :
    ∃ τ ∈ P.members s, CorrectsOn π a r gen z σ τ := by
  obtain ⟨v,hv⟩ := mem_relative.mp hz
  have hc := est.lower _ (P.small hs) v
  rw [hv] at hc
  have hvc := hc.trans (mul_le_of_le_one_right est.factor.le (h.entries_norm _))
  obtain ⟨hy,he⟩ := ha _ (P.small hs) v hvc
  obtain ⟨τ,ht⟩ := P.realize _ (hy.trans hm)
  rw [ht.value, (P.at_point hs).value, hv] at he
  exact ⟨τ,⟨_,hy,ht⟩,correctsOn_of_entries h
    (he.trans (pow_le_pow_of_le_one (norm_nonneg _) h.small.le (Nat.add_le_add_left hr a)))⟩

include h hm est in
theorem approximate (hs : σ ∈ P.members s) (r : ℕ) {z : Cochain β ι R}
    (hz : z ∈ relative j (σ ∘ gen) (D (P.point hs))) :
    ∃ a, r ≤ a ∧ ∃ τ ∈ P.members s, CorrectsOn π a r gen z σ τ := by
  obtain ⟨a,har,ha⟩ := est.approximate r
  obtain ⟨v,hv⟩ := mem_relative.mp hz
  have hc := est.lower _ (P.small hs) v
  rw [hv] at hc
  have hvc := hc.trans (mul_le_of_le_one_right est.factor.le (h.entries_norm _))
  obtain ⟨hy,he⟩ := ha _ (P.small hs) v hvc
  obtain ⟨τ,ht⟩ := P.realize _ (hy.trans hm)
  rw [ht.value, (P.at_point hs).value, hv] at he
  exact ⟨a,har,τ,⟨_,hy,ht⟩,correctsOn_of_entries h he⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsUltrametricDist E]

def generatorFamily (h : IntegralBall j π) (hm : s ≤ m) (est : Estimates (j π) w d s C F D) :
    GeneratorFamily π w d (Fintype.card u) gen σ₀ where
  deep := est.deep
  dense := P.dense
  members := P.members s
  center := P.central est.radius
  continuous := fun _ hs => (P.at_point hs).cont
  det := fun _ hs => (P.at_point hs).det
  congr := fun _ hs => P.congr h est hs (P.central est.radius) le_rfl
  L := fun σ hs => relative j (σ ∘ gen) (D (P.point hs))
  dim := fun _ hs => relative_dim h est.factor (est.lower _ (P.small hs))
  saturated := fun _ _ _ hz => relative_sat h hz
  cobound := fun _ hs => relative_cobound (P.at_point hs).conjugations
  constant := by
    intro σ hs r hr
    let ht := P.central est.radius
    exact relative_eq h est.factor (est.lower _ (P.small hs)) (est.lower _ (P.small ht))
      ((est.directions _ (P.small hs) _ (P.small ht)).trans
        (pow_le_pow_of_le_one (norm_nonneg _) h.small.le hr)) (P.congr h est hs ht hr)
  approximate := fun _ hs r _ hz => P.approximate h hm est hs r hz
  correct := fun _ hs a ha _ hr _ hz => P.translate h hm est hs hr (est.correct a ha) hz

end Parameters

end NewProof.Local
