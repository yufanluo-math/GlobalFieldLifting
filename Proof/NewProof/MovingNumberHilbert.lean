module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuous Hilbert 90

The subgroup on which a cocycle is trivial is open, even when it
is not normal. Distinct cosets give distinct embeddings of its fixed
field, so Dedekind independence gives a nonzero twisted sum.
-/
noncomputable section
namespace NewProof.Moving.Number
open IntermediateField
set_option maxRecDepth 6500
set_option maxHeartbeats 340000

variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]

theorem hilbert90 (c : Gal(E/F) → Eˣ) (lc : IsLocallyConstant c)
    (hc : ∀ g h, c (g*h) = c g * (g • c h)) :
    ∃ b : Eˣ, ∀ g, c g = (g • b) / b := by
  classical
  have e : c 1 = 1 := by
    have h := hc 1 1
    simpa only [one_mul,one_smul,left_eq_mul] using h
  let H : ClosedSubgroup Gal(E/F) := {
    carrier := {g | c g = 1}
    one_mem' := e
    mul_mem' := fun {g h} (a : c g = 1) (b : c h = 1) => by
      change c (g*h) = 1
      rw [hc,a,b,smul_one,one_mul]
    inv_mem' := fun {g} (a : c g = 1) => by
      change c g⁻¹ = 1
      have h := hc g⁻¹ g
      rwa [inv_mul_cancel,e,a,smul_one,mul_one,eq_comm] at h
    isClosed' := lc.isClosed_fiber 1 }
  let Q := Gal(E/F) ⧸ H.toSubgroup
  let q : Gal(E/F) → Q := QuotientGroup.mk
  obtain ⟨s,hs⟩ := (show Function.Surjective q from QuotientGroup.mk_surjective).hasRightInverse
  have same (g h : Gal(E/F)) : q g = q h ↔ c g = c h := by
    rw [show (q g = q h) ↔ g⁻¹*h ∈ H.toSubgroup from QuotientGroup.eq]
    change c (g⁻¹*h) = 1 ↔ _
    have a := hc g⁻¹ g
    rw [inv_mul_cancel,e] at a
    rw [hc,a,mul_right_inj,eq_comm]
    exact (MulAction.injective g⁻¹).eq_iff
  have : Finite (Set.range c) := lc.range_finite
  have : Finite Q := Finite.of_injective (fun x : Q => (⟨c (s x),s x,rfl⟩ : Set.range c)) (by
    intro x y he
    exact (hs x).symm.trans (((same _ _).mpr (congrArg Subtype.val he)).trans (hs y)))
  let : Fintype Q := Fintype.ofFinite _
  let L := fixedField H.toSubgroup
  let ρ : Q → (L →* E) := fun x => (s x).toAlgHom.toMonoidHom.comp L.val.toMonoidHom
  have inj : Function.Injective ρ := by
    intro x y eq
    have h : (s x)⁻¹ * s y ∈ H.toSubgroup := by
      rw [← InfiniteGalois.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have h₁ : s x z = s y z := DFunLike.congr_fun eq (⟨z,hz⟩ : L)
      change (s x).symm (s y z) = z
      rw [← h₁,AlgEquiv.symm_apply_apply]
    exact (hs x).symm.trans ((show q (s x) = q (s y) from QuotientGroup.eq.mpr h).trans (hs y))
  have ind := (linearIndependent_monoidHom L E).comp ρ inj
  obtain ⟨a,ha⟩ : ∃ a : L, (∑ x : Q, (c (s x)).val * ρ x a) ≠ 0 := by
    by_contra! h
    have hz : (∑ x : Q, (c (s x)).val • (ρ x : L → E)) = 0 := by
      funext z
      rw [Finset.sum_apply]
      exact h z
    exact (c (s (q 1))).ne_zero ((Fintype.linearIndependent_iff.mp ind _ hz) (q 1))
  let u := ∑ x : Q, (c (s x)).val * ρ x a
  have hu (g : Gal(E/F)) : g u * (c g).val = u := by
    unfold u
    rw [map_sum,Finset.sum_mul]
    apply Fintype.sum_bijective (fun x : Q => g • x) (MulAction.bijective g)
    intro x
    have h : q (g*s x) = q (s (g • x)) := by
      change g • q (s x) = _
      rw [hs,hs]
    have h₁ : c (g*s x) = c (s (g • x)) := (same _ _).mp h
    have h₂ : g (ρ x a) = ρ (g • x) a := by
      have t := QuotientGroup.eq.mp (show QuotientGroup.mk (g*s x) =
          (QuotientGroup.mk (s (g • x)) : Q) from h)
      have e' := (mem_fixedField_iff _ _).mp a.property _ t
      change (g * s x).symm (s (g • x) a) = _ at e'
      have ha' := congrArg (g * s x) e'.symm
      rw [AlgEquiv.apply_symm_apply] at ha'
      exact ha'
    rw [map_mul,h₂,← h₁,hc,Units.val_mul, mul_right_comm,mul_comm _ (c g).val]
    rfl
  let b := Units.mk0 u ha
  refine ⟨b⁻¹,fun g => ?_⟩
  rw [AlgEquiv.smul_units_def,map_inv,div_inv_eq_mul,eq_comm,inv_mul_eq_iff_eq_mul]
  exact Units.ext (hu g).symm

#print axioms hilbert90
end NewProof.Moving.Number
