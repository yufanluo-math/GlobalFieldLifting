module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.DiagonalReduction
public import NewProof.DiagonalModel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Retaining the full determinant

Use a second truncation, of precision p^(r+1), solely to record the
exponent of 1+X. This avoids having to extend an exponent map from a
dense subgroup by continuity. The order calculation includes p=2.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries
open scoped PowerSeries.WithPiTopology

variable {Δ k n : Type*} [CommGroup Δ] [Field k] [Fintype n] [DecidableEq n]

theorem cyclic_recorder {A : Type*} [Group A] (a : A) (z : Δ)
    (hz : z ^ orderOf a = 1) :
    ∃ d : Subgroup.zpowers a →* Δ, d ⟨a,Subgroup.mem_zpowers a⟩ = z := by
  have h (x : Subgroup.zpowers a) : ∃ i : ℤ, a^i = x.val :=
    Subgroup.mem_zpowers_iff.mp x.prop
  choose i hi using h
  have hz' (x : Subgroup.zpowers a) (j : ℤ) (hj : a^j = x.val) : z^(i x) = z^j := by
    have ha : a^(i x - j) = 1 := by rw [zpow_sub, hi, hj, mul_inv_cancel]
    have he := Int.ofNat_dvd.mpr (orderOf_dvd_of_pow_eq_one hz)
    have he' := orderOf_dvd_iff_zpow_eq_one.mpr ha
    have hb : z^(i x - j) = 1 := orderOf_dvd_iff_zpow_eq_one.mp (dvd_trans he he')
    rwa [zpow_sub, ← div_eq_mul_inv, div_eq_one] at hb
  refine ⟨{ toFun := fun x => z^(i x)
            map_one' := by rw [hz' 1 0 (by simp), zpow_zero]
            map_mul' := fun x y => by
              rw [hz' (x*y) (i x + i y) (by rw [zpow_add, hi, hi]; rfl), zpow_add] }, ?_⟩
  exact (hz' _ 1 (zpow_one a)).trans (zpow_one z)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem truncation_order (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ) :
    orderOf (Units.map (algebraMap k⟦X⟧ (Level k (p^(r+1)))).toMonoidHom (principalUnit k))
    = p^(r+1) := by
  let q := algebraMap k⟦X⟧ (Level k (p^(r+1)))
  let : CharP k⟦X⟧ p := ⟨fun m => by
    have he := (C_injective (R := k)).eq_iff (a := (m : k)) (b := 0)
    simpa using he.trans (CharP.cast_eq_zero_iff k p m)⟩
  let a := Units.map q.toMonoidHom (principalUnit k)
  have he (j : ℕ) : (a^(p^j)).val = 1 + q (X^(p^j)) := by
    rw [Units.val_pow_eq_pow_val]
    change (q (principalUnit k).val)^(p^j) = _
    rw [principalUnit_val, ← map_pow, add_pow_char_pow, one_pow, map_add, map_one]
  apply orderOf_eq_prime_pow
  · intro h
    have h' := congrArg Units.val (show a^(p^r) = 1 from h)
    rw [he, Units.val_one, add_eq_left] at h'
    have hz := Ideal.Quotient.eq_zero_iff_mem.mp h'
    change (X : k⟦X⟧)^(p^r) ∈ (Ideal.span {X})^(p^(r+1)) at hz
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at hz
    have hlt : p^r < p^(r+1) := pow_lt_pow_right₀ (Fact.out : Nat.Prime p).one_lt (by omega)
    exact one_ne_zero ((coeff_X_pow_self _).symm.trans (hz _ hlt))
  · apply Units.ext
    rw [he, Units.val_one, add_eq_left]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [LiftingAudit.principalAdicIdeal, Ideal.span_singleton_pow]
    exact Ideal.subset_span rfl

variable [TopologicalSpace k] [DiscreteTopology k] [TopologicalSpace Δ]

theorem determinant_recorder (i₀ : n) {z : Δ} {r : ℕ} (hz : z^(p^r) = 1) :
    ∃ d : model k i₀ →* Δ, Continuous d ∧
      (∀ x : model k i₀, x.val ∈ principalSL X → d x = 1) ∧
      (∀ (i : n) (x : model k i₀), x.val = marker i (principalUnit k) → d x = z) := by
  let N := p^(r+1)
  let q := algebraMap k⟦X⟧ (Level k N)
  let a := Units.map q.toMonoidHom (principalUnit k)
  let : DiscreteTopology (Level k N) := level_discrete N
  have ha : z^orderOf a = 1 := by
    rw [show orderOf a = p^(r+1) from truncation_order k p r, pow_succ, pow_mul, hz, one_pow]
  obtain ⟨e,he⟩ := cyclic_recorder a z ha
  let D : GL n k⟦X⟧ →* (Level k N)ˣ :=
    (Units.map q.toMonoidHom).comp GeneralLinearGroup.det
  have hc : Continuous D :=
    (Units.continuous_map (f := q.toMonoidHom) (level_continuous N)).comp
      GeneralLinearGroup.continuous_det
  have hd (x : GL n k⟦X⟧) (hx : x ∈ principalSL X) : D x = 1 := by
    rw [show D x = Units.map q.toMonoidHom (GeneralLinearGroup.det x) from rfl,
      show GeneralLinearGroup.det x = 1 from hx.2, map_one]
  have hm (i : n) : D (marker i (principalUnit k)) = a := by
    unfold D
    rw [MonoidHom.comp_apply, marker_det]
  have hr : model k i₀ ≤ (Subgroup.zpowers a).comap D := by
    apply Subgroup.topologicalClosure_minimal
    · refine sup_le (fun x hx => ?_) (Subgroup.zpowers_le.mpr ?_)
      · change D x ∈ Subgroup.zpowers a
        rw [hd x hx]; exact Subgroup.one_mem _
      · change D (marker i₀ (principalUnit k)) ∈ Subgroup.zpowers a
        rw [hm]; exact Subgroup.mem_zpowers _
    · exact (isClosed_discrete (Subgroup.zpowers a : Set (Level k N)ˣ)).preimage hc
  let d := (D.comp (model k i₀).subtype).codRestrict (Subgroup.zpowers a) (fun x => hr x.prop)
  have hcd : Continuous d := (hc.comp continuous_subtype_val).subtype_mk _
  refine ⟨e.comp d, (show Continuous e from continuous_of_discreteTopology).comp hcd, ?_, ?_⟩
  · intro x hx
    rw [MonoidHom.comp_apply, show d x = 1 from Subtype.ext (hd _ hx), map_one]
  · intro i x hx
    rw [MonoidHom.comp_apply, show d x = ⟨a,Subgroup.mem_zpowers a⟩ from
      Subtype.ext (show D x.val = a by rw [hx, hm]), he]

#print axioms determinant_recorder
end NewProof.Diagonal
