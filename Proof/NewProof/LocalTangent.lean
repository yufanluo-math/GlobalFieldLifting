module

public import NewProof.LocalIntegralBall
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral tangent lattices in the generator matrices. To compute
the rank we bound both maps between the parameter lattice and the
intersection with the integral matrices by fixed scalar denominators.
No diagonalization or choice of a maximal minor is required. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology

variable {R E u β ι : Type} [CommRing R] [NontriviallyNormedField E]

private theorem compare_dim [IsDomain R] {A B V : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Finite R B] [AddCommGroup V] [Module E V]
    {j : R →+* E} {P : A →ₛₗ[j] V} {Q : B →ₛₗ[j] V} (hp : Function.Injective P)
    (hq : Function.Injective Q) {b : E} (hb : b ≠ 0)
    (hs : ∀ x, ∃ y, Q y = b • P x) : Module.finrank R A ≤ Module.finrank R B := by
  choose f hf using hs
  let L : A →ₗ[R] B :=
    { toFun := f
      map_add' := fun x y => hq (by rw [hf, map_add, map_add, hf, hf, smul_add])
      map_smul' := fun a x => hq (by
        rw [hf, map_smulₛₗ, map_smulₛₗ, hf, smul_comm b]
        rfl) }
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro x y he
  have he' : f x = f y := he
  exact hp (smul_right_injective V hb ((hf x).symm.trans ((congrArg Q he').trans (hf y))))

variable [Fintype u] [Fintype β] [Fintype ι]
  {j : R →+* E} {π : R} {D : (u → E) →L[E] (Coords β ι → E)} {C : ℝ}

/-- The raw tangent lattice, before trivializing on the right. -/
def tangent (j : R →+* E) (D : (u → E) →L[E] (Coords β ι → E)) :
    Submodule R (Cochain β ι R) where
  carrier := {z | ∃ v, D v = entriesOf j z}
  zero_mem' := ⟨0, by rw [map_zero]; ext; exact (map_zero j).symm⟩
  add_mem' := by
    rintro x y ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w, by rw [map_add, hv, hw, entriesOf_add]⟩
  smul_mem' := by
    rintro a x ⟨v,hv⟩
    exact ⟨j a • v, by rw [map_smul, hv, entriesOf_smul]⟩

omit [Fintype u] [Fintype β] [Fintype ι] in
theorem tangent_sat (h : IntegralBall j π) {z : Cochain β ι R}
    (hz : π • z ∈ tangent j D) : z ∈ tangent j D := by
  obtain ⟨v,hv⟩ := hz
  exact ⟨(j π)⁻¹ • v, by rw [map_smul, hv, entriesOf_smul, inv_smul_smul₀ h.nonzero]⟩

def tangentRead (j : R →+* E) (D : (u → E) →L[E] (Coords β ι → E)) :
    (tangent j D) →ₛₗ[j] (Coords β ι → E) where
  toFun z := entriesOf j z.val
  map_add' _ _ := entriesOf_add j _ _
  map_smul' _ _ := entriesOf_smul j _ _

def tangentParam (j : R →+* E) (D : (u → E) →L[E] (Coords β ι → E)) :
    (u → R) →ₛₗ[j] (Coords β ι → E) where
  toFun x := D (read j x)
  map_add' x y := by rw [read_add, map_add]
  map_smul' a x := by rw [read_smul, map_smul]

theorem injective_of_bound (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) : Function.Injective D := by
  intro x y he
  have h := hb (x-y)
  rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem tangent_dim [IsDomain R] [IsDiscreteValuationRing R] (h : IntegralBall j π)
    (hc : 0 < C) (hb : ∀ x, ‖x‖ ≤ C * ‖D x‖) :
    Module.finrank R (tangent j D) = Fintype.card u := by
  classical
  have hp : Function.Injective (tangentParam j D) := (injective_of_bound hb).comp h.read_injective
  have hq : Function.Injective (tangentRead j D) :=
    fun _ _ he => Subtype.ext (h.entries_injective he)
  rw [← Module.finrank_pi R]
  apply le_antisymm
  · obtain ⟨a, ha⟩ := (h.eventually_small zero_lt_one C).exists
    apply compare_dim hq hp (pow_ne_zero a h.nonzero)
    intro z
    obtain ⟨v,hv⟩ := z.property
    have hvc : ‖v‖ ≤ C := (hb v).trans (by
      rw [hv]
      exact mul_le_of_le_one_right hc.le (h.entries_norm z.val))
    have hn : ‖(j π)^a • v‖ ≤ 1 := by
      rw [norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_left hvc (h.positive a).le).trans ha.le
    obtain ⟨y,hy⟩ := h.read_of_norm hn
    refine ⟨y,?_⟩
    change D (read j y) = (j π)^a • entriesOf j z.val
    rw [hy, map_smul, hv]
  · obtain ⟨a, ha⟩ := (h.eventually_small zero_lt_one ‖D‖).exists
    apply compare_dim hp hq (pow_ne_zero a h.nonzero)
    intro x
    have hn : ‖(j π)^a • D (read j x)‖ ≤ 1 := by
      rw [norm_smul, norm_pow]
      have hx := (D.le_opNorm (read j x)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (h.read_norm x))
      exact (mul_le_mul_of_nonneg_left hx (h.positive a).le).trans ha.le
    obtain ⟨z,hz⟩ := h.entries_of_norm hn
    exact ⟨⟨z, (j π)^a • read j x, by rw [map_smul, hz]⟩, hz⟩

end NewProof.Local
