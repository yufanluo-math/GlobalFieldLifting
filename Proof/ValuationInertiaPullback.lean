module

public import FunctionFieldRestrictedLocalization

@[expose] public section


noncomputable section

namespace LiftingAudit.ValuationInertiaPullback

open IsLocalRing
open scoped Pointwise

variable {K F L E : Type*} [Field K] [Field F] [Field L] [Field E]
  [Algebra K L] [Algebra F E]

/-- The map on valuation rings along a pullback reflects units. -/
theorem pullback_isLocalHom (w : ValuationSubring E) (j : L →+* E) :
    IsLocalHom ((j.comp (w.comap j).toSubring.subtype).codRestrict w.toSubring (fun z => z.property)) := by
  constructor
  intro z hz
  let u := hz.unit
  have hu : (u.val : E) = j (z : L) := congrArg Subtype.val hz.unit_spec
  have hprod : j (z : L) * ((u⁻¹).val : E) = 1 := by
    rw [← hu]
    exact congrArg Subtype.val u.mul_inv
  have hnonzero : (z : L) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hprod
    exact zero_ne_one hprod
  have hmem : j (z : L)⁻¹ ∈ w := by
    have hi : (j (z : L))⁻¹ = ((u⁻¹).val : E) :=
      mul_left_cancel₀ ((map_ne_zero j).mpr hnonzero) ((mul_inv_cancel₀ ((map_ne_zero j).mpr hnonzero)).trans hprod.symm)
    rw [map_inv₀, hi]
    exact (u⁻¹).val.property
  let zinv : w.comap j := ⟨(z : L)⁻¹, hmem⟩
  exact isUnit_iff_exists_inv.mpr ⟨zinv, Subtype.ext (mul_inv_cancel₀ hnonzero)⟩

/-- An equivariant restriction of field automorphisms takes valuation
inertia into valuation inertia for the actual pullback valuation. -/
theorem inertia_restrict (w : ValuationSubring E) (j : L →+* E)
    (σ : L ≃ₐ[K] L) (τ : w.decompositionSubgroup F)
    (hj : ∀ x : L, j (σ x) = τ.1 (j x)) (hτ : τ ∈ w.inertiaSubgroup F) :
    ∃ σ' : (w.comap j).decompositionSubgroup K, σ'.1 = σ ∧ σ' ∈ (w.comap j).inertiaSubgroup K := by
  let w₀ := w.comap j
  have hpres (x : L) : σ • x ∈ w₀ ↔ x ∈ w₀ := by
    change j (σ x) ∈ w ↔ j x ∈ w
    rw [hj]
    have ht : τ.1 • w = w := τ.property
    rw [show τ.1 (j x) = τ.1 • j x from rfl]
    exact (Iff.of_eq (congrArg (fun W : ValuationSubring E => τ.1 • j x ∈ W) ht.symm)).trans
      ValuationSubring.smul_mem_pointwise_smul_iff
  have hstab : σ ∈ w₀.decompositionSubgroup K := by
    change σ • w₀ = w₀
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    simpa only [smul_inv_smul] using (hpres (σ⁻¹ • x)).symm
  let σ' : w₀.decompositionSubgroup K := ⟨σ, hstab⟩
  refine ⟨σ', rfl, ?_⟩
  let e := MulSemiringAction.toRingAut (w₀.decompositionSubgroup K) (ResidueField w₀)
  change e σ' = 1
  apply RingEquiv.ext
  intro a
  obtain ⟨z, rfl⟩ := residue_surjective (R := w₀) a
  let θ : w₀ →+* w := (j.comp w₀.toSubring.subtype).codRestrict w.toSubring (fun z => z.property)
  let : IsLocalHom θ := pullback_isLocalHom w j
  apply (ResidueField.map θ).injective
  change ResidueField.map θ (residue w₀ (σ' • z)) = ResidueField.map θ (residue w₀ z)
  rw [ResidueField.map_residue, ResidueField.map_residue]
  have hθ : θ (σ' • z) = τ • θ z := Subtype.ext (hj z)
  rw [hθ]
  let et := MulSemiringAction.toRingAut (w.decompositionSubgroup F) (ResidueField w)
  change et τ (residue w (θ z)) = residue w (θ z)
  rw [show et τ = 1 from hτ]
  rfl

#print axioms inertia_restrict

end LiftingAudit.ValuationInertiaPullback
