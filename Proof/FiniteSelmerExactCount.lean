module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section

namespace LiftingAudit.FiniteSelmerExactCount

variable {X₁ Y₁ C₂ X₂ Y₂ C₃ : Type*}
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup C₂]
  [AddCommGroup X₂] [AddCommGroup Y₂] [AddCommGroup C₃]

/-- Cardinality decomposes through the kernel and the range. -/
theorem card_map {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :
    Nat.card X = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

private theorem ker_eq_range {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] {f : X →+ Y} {g : Y →+ Z} (h : Function.Exact f g) : g.ker = f.range := by
  ext y
  exact h y

private theorem card_exact_chain
    (f : X₁ →+ Y₁) (b : Y₁ →+ C₂) (g : C₂ →+ X₂) (h : X₂ →+ Y₂) (j : Y₂ →+ C₃)
    (hfb : Function.Exact f b) (hbg : Function.Exact b g) (hgh : Function.Exact g h)
    (hhj : Function.Exact h j) (hj : Function.Surjective j) :
    Nat.card f.ker * Nat.card X₂ * Nat.card Y₁ * Nat.card C₃ =
      Nat.card C₂ * Nat.card X₁ * Nat.card Y₂ := by
  have h₁ := card_map f
  have h₂ := card_map b
  have h₃ := card_map g
  have h₄ := card_map h
  have h₅ := card_map j
  have hJ : Nat.card j.range = Nat.card C₃ := by
    rw [AddMonoidHom.range_eq_top.mpr hj]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [ker_eq_range hfb] at h₂
  rw [ker_eq_range hbg] at h₃
  rw [ker_eq_range hgh] at h₄
  rw [ker_eq_range hhj, hJ] at h₅
  rw [h₁, h₂, h₃, h₄, h₅]
  ring

variable (f : X₁ →+ Y₁) (b : Y₁ →+ C₂) (g : C₂ →+ X₂)
  (h : X₂ →+ Y₂) (j : Y₂ →+ C₃) (L : AddSubgroup Y₁)

/-- The degree-one Selmer condition is the inverse image of the allowed
local subgroup under the actual localization map. -/
abbrev primal : AddSubgroup X₁ := L.comap f

/-- The local subgroup maps into the obstruction group. -/
abbrev obstructionPart : AddSubgroup C₂ := L.map b

/-- Quotienting the first local term by the allowed conditions and the
middle term by their image preserves exactness. Taking cardinalities
gives the Euler product with the actual Selmer subgroup on the left. -/
theorem card_with_local_conditions
    (hfb : Function.Exact f b) (hbg : Function.Exact b g) (hgh : Function.Exact g h)
    (hhj : Function.Exact h j) (hj : Function.Surjective j) :
    Nat.card (primal f L) * Nat.card X₂ * Nat.card Y₁ * Nat.card C₃ =
      Nat.card (C₂ ⧸ obstructionPart b L) * Nat.card X₁ * Nat.card Y₂ * Nat.card L := by
  let L' := obstructionPart b L
  let q₁ := QuotientAddGroup.mk' L
  let q₂ := QuotientAddGroup.mk' L'
  let f' := q₁.comp f
  let b' := QuotientAddGroup.lift L (q₂.comp b) (by
    intro x hx
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, hx, rfl⟩)
  let g' := QuotientAddGroup.lift L' g (by
    rintro _ ⟨x, -, rfl⟩
    exact (hbg _).2 ⟨x, rfl⟩)
  have hfb' : Function.Exact f' b' := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L y
    change q₂ (b x) = 0 ↔ _
    constructor
    · intro hx
      obtain ⟨w, hw, he⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
      have hzero : b (x - w) = 0 := by rw [map_sub, he, sub_self]
      obtain ⟨z, hz⟩ := (hfb _).1 hzero
      refine ⟨z, ?_⟩
      change q₁ (f z) = q₁ x
      have hw' : q₁ w = 0 := (QuotientAddGroup.eq_zero_iff _).2 hw
      rw [hz, map_sub, hw', sub_zero]
    · rintro ⟨z, hz⟩
      have hz' := congrArg b' hz
      change q₂ (b (f z)) = q₂ (b x) at hz'
      rw [(hfb _).2 ⟨z, rfl⟩, map_zero] at hz'
      exact hz'.symm
  have hbg' : Function.Exact b' g' := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L' z
    change g x = 0 ↔ _
    constructor
    · intro hx
      obtain ⟨w, rfl⟩ := (hbg _).1 hx
      exact ⟨q₁ w, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective L w
      have hw' := congrArg g' hw
      change g (b y) = g x at hw'
      rw [(hbg _).2 ⟨y, rfl⟩] at hw'
      exact hw'.symm
  have hgh' : Function.Exact g' h := by
    intro x
    rw [hgh x]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨q₂ z, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective L' z
      exact ⟨y, hz⟩
  have hA : f'.ker = primal f L := by
    ext x
    exact QuotientAddGroup.eq_zero_iff _
  have hcard := card_exact_chain f' b' g' h j hfb' hbg' hgh' hhj hj
  rw [hA] at hcard
  calc
    _ = (Nat.card (primal f L) * Nat.card X₂ * Nat.card (Y₁ ⧸ L) * Nat.card C₃) * Nat.card L := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L]
      ring
    _ = _ := by rw [hcard]

#print axioms card_with_local_conditions

end LiftingAudit.FiniteSelmerExactCount
