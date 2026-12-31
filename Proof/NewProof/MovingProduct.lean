module
public import Mathlib.Data.Fintype.BigOperators

public import NewProof.MovingKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Prescribed evaluations against earlier solutions and all dual tests.
The auxiliary element does not change the chosen finite extension F. -/
noncomputable section
namespace NewProof.Moving
open Finset

variable {G Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  [Fintype Γ] [DecidableEq Γ] [Fintype I]
  {σ : G →* Γ} {m : ℕ} [NeZero m] (χ : Γ →* (ZMod m)ˣ)
local notation "A" => ZMod m
local notation "U" => Row Γ A

theorem tagged_product (surj : Function.Surjective σ) (F : G →* E)
    (τ : I → G) (ht : ∀ j, σ (τ j) = 1) (hf : ∀ j, F (τ j) = 1) (x : I → U) :
    ∃ y : G, σ y = 1 ∧ F y = 1 ∧
      (∀ i : I, ∀ d : G → U, Crossed σ d → d (τ i) = atom 1 →
        (∀ j, j ≠ i → d (τ j) = 0) → d y = x i) ∧
      ∀ ψ : G → Covectors Γ A, DualCrossed σ χ ψ →
        ψ y (atom 1) = ∑ j, ψ (τ j) (dagger χ (x j)) := by
  classical
  choose lift hl using surj
  let g (j : I × Γ) := lift j.2 * τ j.1 * (lift j.2)⁻¹
  let n (j : I × Γ) := (x j.1 j.2).val
  obtain ⟨y,sy,fy,ev⟩ := kernel_product (σ := σ) F g n
    (fun j => by simp [g,ht]) (fun j => by simp [g,hf]) univ
  refine ⟨y,sy,fy,?_,?_⟩
  · intro i d hd h1 h0
    rw [ev _ d hd.onKernel,Fintype.sum_prod_type]
    have eq (j : I) (a : Γ) : n (j,a) • d (g (j,a)) = x j a • reg a (d (τ j)) := by
      change (x j a).val • d (lift a * τ j * (lift a)⁻¹) = _
      rw [hd.conjugate _ _ (ht j),hl, ← Nat.cast_smul_eq_nsmul A,ZMod.natCast_zmod_val]
    simp_rw [eq]
    rw [Fintype.sum_eq_single i (fun j hj => by simp [h0 j hj])]
    simp_rw [h1,reg_atom,mul_one]
    exact expand (x i)
  · intro ψ hψ
    rw [ev _ ψ hψ.onKernel,Fintype.sum_prod_type, LinearMap.sum_apply]
    refine sum_congr rfl (fun j _ => ?_)
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ a : Γ, x j a * ψ (τ j) (dagger χ (atom a)) := by
        refine sum_congr rfl (fun a _ => ?_)
        rw [LinearMap.smul_apply]
        change (x j a).val • ψ (lift a * τ j * (lift a)⁻¹) (atom 1) = _
        rw [hψ.conjugate _ _ (ht j),hl, ← dualReg_atom,
          ← Nat.cast_smul_eq_nsmul A, ZMod.natCast_zmod_val]
        rfl
      _ = _ := by
        conv => rhs; rw [← expand (x j)]
        rw [map_sum,map_sum]
        exact sum_congr rfl fun a _ => by rw [map_smul,map_smul,smul_eq_mul]

theorem prescribed_product (surj : Function.Surjective σ) (F : G →* E)
    (τ : I → G) (ht : ∀ j, σ (τ j) = 1) (hf : ∀ j, F (τ j) = 1) (x : I → U)
    (φ Δ : G) (hp : σ φ = 1) (hΔ : Δ ∈ ⁅σ.ker,σ.ker⁆) :
    ∃ y : G, σ y = 1 ∧ F y = F (φ*Δ) ∧
      (∀ i : I, ∀ d : G → U, Crossed σ d → d φ = 0 → d (τ i) = atom 1 →
        (∀ j, j ≠ i → d (τ j) = 0) → d y = x i) ∧
      ∀ ψ : G → Covectors Γ A, DualCrossed σ χ ψ →
        ψ y (atom 1) = ψ φ (atom 1) + ∑ j, ψ (τ j) (dagger χ (x j)) := by
  obtain ⟨z,sz,fz,hd,hψ⟩ := tagged_product χ surj F τ ht hf x
  have sΔ : σ Δ = 1 := ((show OnKernel σ (fun _ => (0 : A)) from
    fun _ _ _ _ => (zero_add _).symm).comm hΔ).1
  have joint : σ (φ*Δ) = 1 := by rw [map_mul,hp,sΔ,one_mul]
  refine ⟨φ*Δ*z, by rw [map_mul,joint,sz,one_mul], by rw [map_mul,fz,mul_one],?_,?_⟩
  · intro i d c hφ hi hrest
    rw [c.onKernel _ _ joint sz, c.onKernel _ _ hp sΔ,hφ,(c.onKernel.comm hΔ).2,
      hd i d c hi hrest,zero_add,zero_add]
  · intro ψ c
    rw [c.onKernel _ _ joint sz,c.onKernel _ _ hp sΔ,(c.onKernel.comm hΔ).2,
      add_zero,LinearMap.add_apply,hψ ψ c]

#print axioms tagged_product
#print axioms prescribed_product
end NewProof.Moving
end
