module

public import NewProof.BrauerLocal
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Evaluation on G_L, including the commutator ambiguity and arbitrary
products of conjugated inertia elements. No ordering of a noncommutative
group product is implicit in a sum.
-/
noncomputable section
namespace NewProof.Moving
open Finset
open scoped commutatorElement

variable {G Γ E : Type} [Group G] [Group Γ] [Group E] {σ : G →* Γ}
  {M : Type} [AddCommGroup M]

/-- Only the restriction of the function is a homomorphism. -/
def OnKernel (σ : G →* Γ) (f : G → M) : Prop :=
  ∀ x y, σ x = 1 → σ y = 1 → f (x*y) = f x + f y

namespace OnKernel
variable {f : G → M} (h : OnKernel σ f)
include h

theorem one : f 1 = 0 := by
  have e := h 1 1 (map_one _) (map_one _)
  rw [one_mul] at e
  exact add_left_cancel ((add_zero _).trans e).symm

theorem inv (x : G) (hx : σ x = 1) : f x⁻¹ = -f x := by
  have e := h x⁻¹ x (by rw [map_inv,hx,inv_one]) hx
  rw [inv_mul_cancel,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem pow (x : G) (hx : σ x = 1) (n : ℕ) : f (x^n) = n • f x := by
  induction n with
  | zero => rw [pow_zero, h.one,zero_smul]
  | succ n ih =>
    rw [pow_succ,h _ _ (by rw [map_pow,hx,one_pow]) hx,ih,succ_nsmul]

theorem zpow (x : G) (hx : σ x = 1) (z : ℤ) : f (x^z) = z • f x := by
  cases z with
  | ofNat n => simp [h.pow x hx]
  | negSucc n =>
    rw [zpow_negSucc,h.inv _ (by rw [map_pow,hx,one_pow]),h.pow x hx]
    simp

theorem comm {Δ : G} (hΔ : Δ ∈ ⁅σ.ker,σ.ker⁆) : σ Δ = 1 ∧ f Δ = 0 := by
  let K : Subgroup G :=
    { carrier := {u | σ u = 1 ∧ f u = 0}
      one_mem' := ⟨map_one _,h.one⟩
      inv_mem' := fun {x} hx => ⟨by rw [map_inv,hx.1,inv_one],by rw [h.inv x hx.1,hx.2,neg_zero]⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨by rw [map_mul,hx.1,hy.1,one_mul],by rw [h x y hx.1 hy.1,hx.2,hy.2,add_zero]⟩ }
  have le : ⁅σ.ker,σ.ker⁆ ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change σ x = 1 at hx
    change σ y = 1 at hy
    change σ ⁅x,y⁆ = 1 ∧ f ⁅x,y⁆ = 0
    rw [commutatorElement_def]
    refine ⟨by simp [hx,hy], ?_⟩
    rw [h _ _ (by simp [hx,hy]) (by simp [hy]),h _ _ (by simp [hx,hy]) (by simp [hx]),
      h _ _ hx hy,h.inv _ hx,h.inv _ hy]
    abel
  exact le hΔ
end OnKernel

variable [TopologicalSpace G] {A : Type} [CommRing A] {χ : Γ →* Aˣ}
abbrev Covectors (Γ A : Type) [CommRing A] := Row Γ A →ₗ[A] A

structure DualCrossed (σ : G →* Γ) (χ : Γ →* Aˣ) (ψ : G → Covectors Γ A) : Prop where
  lc : IsLocallyConstant ψ
  add : ∀ x y v, ψ (x*y) v = ψ x v + (χ (σ x) : A) * ψ y (reg (σ x)⁻¹ v)

variable {d : G → Row Γ A} {ψ : G → Covectors Γ A}

theorem Crossed.onKernel (hd : Crossed σ d) : OnKernel σ d := by
  intro x y hx _
  rw [hd.add,hx,reg_one]

theorem DualCrossed.onKernel (hψ : DualCrossed σ χ ψ) : OnKernel σ ψ := by
  intro x y hx _
  apply LinearMap.ext
  intro v
  rw [hψ.add,hx,map_one,Units.val_one,inv_one,reg_one,one_mul,LinearMap.add_apply]

theorem Crossed.conjugate (hd : Crossed σ d) (x t : G) (ht : σ t = 1) :
    d (x*t*x⁻¹) = reg (σ x) (d t) := by
  have hz := hd.add x x⁻¹
  rw [mul_inv_cancel,hd.one] at hz
  rw [hd.add,hd.add,map_mul,ht,mul_one,add_right_comm,←hz,zero_add]

theorem DualCrossed.conjugate (hψ : DualCrossed σ χ ψ) (x t : G) (ht : σ t = 1) (v : Row Γ A) :
    ψ (x*t*x⁻¹) v = (χ (σ x) : A) * ψ t (reg (σ x)⁻¹ v) := by
  have hz := hψ.add x x⁻¹ v
  rw [mul_inv_cancel,hψ.onKernel.one,LinearMap.zero_apply] at hz
  rw [hψ.add,hψ.add,map_mul,ht,mul_one,add_right_comm,←hz,zero_add]

omit [TopologicalSpace G] in
/-- Simultaneous product with prescribed *additive* evaluations, also
on test cocycles that were not chosen when making the product. -/
theorem kernel_product {J : Type} (F : G →* E)
    (g : J → G) (n : J → ℕ) (hg : ∀ j, σ (g j) = 1) (hf : ∀ j, F (g j) = 1)
    (s : Finset J) :
    ∃ x : G, σ x = 1 ∧ F x = 1 ∧
      ∀ (W : Type) [AddCommGroup W] (f : G → W), OnKernel σ f →
        f x = ∑ j ∈ s, n j • f (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, map_one _, map_one _, fun W _ f h => by rw [h.one,sum_empty]⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx,hfx,eval⟩ := ih
    have hp : σ (g j ^ n j) = 1 := by rw [map_pow,hg,one_pow]
    refine ⟨g j ^ n j * x, by rw [map_mul,hp,hx,one_mul],
      by rw [map_mul,map_pow,hf,hfx,one_pow,one_mul], ?_⟩
    intro W inst f h
    rw [h _ _ hp hx,h.pow _ (hg j),eval W f h,sum_insert hj]

#print axioms OnKernel.comm
#print axioms DualCrossed.conjugate
#print axioms kernel_product
end NewProof.Moving
end
