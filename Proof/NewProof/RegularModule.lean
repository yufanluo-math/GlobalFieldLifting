module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! §5.2. The regular module in coefficient coordinates. Products of
basis vectors are evaluated in Γ, which need not be abelian. -/
noncomputable section
namespace NewProof.Moving
open Finset

variable {Γ A : Type*} [Group Γ] [CommRing A]

abbrev Row (Γ A : Type*) := Γ → A

def reg (s : Γ) : Row Γ A →ₗ[A] Row Γ A where
  toFun x i := x (s⁻¹ * i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reg_apply (s : Γ) (x : Row Γ A) (i : Γ) :
    reg s x i = x (s⁻¹ * i) := rfl

@[simp] theorem reg_one (x : Row Γ A) : reg 1 x = x := by ext; simp
theorem reg_mul (s t : Γ) (x : Row Γ A) : reg (s*t) x = reg s (reg t x) := by
  ext; simp [mul_assoc]

/-- χ is the cyclotomic character reduced modulo m. -/
def dagger (χ : Γ →* Aˣ) : Row Γ A →ₗ[A] Row Γ A where
  toFun x i := (χ i⁻¹ : A) * x i⁻¹
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' t x := by
    ext i
    change (χ i⁻¹ : A) * (t * x i⁻¹) = t * ((χ i⁻¹ : A) * x i⁻¹)
    rw [mul_left_comm]

theorem dagger_apply (χ : Γ →* Aˣ) (x : Row Γ A) (i : Γ) :
    dagger χ x i = (χ i⁻¹ : A) * x i⁻¹ := rfl

theorem dagger_involutive (χ : Γ →* Aˣ) : Function.Involutive (dagger χ) := by
  intro x
  ext i
  simp only [dagger_apply, inv_inv, ← mul_assoc]
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul]

variable [DecidableEq Γ]
def atom (i : Γ) : Row Γ A := Pi.single i 1

omit [Group Γ] in
@[simp] theorem atom_same (i : Γ) : atom i i = (1 : A) := by simp [atom]
omit [Group Γ] in
theorem atom_away {i j : Γ} (h : j ≠ i) : atom i j = (0 : A) := Pi.single_eq_of_ne h _

omit [Group Γ] in
theorem atom_apply (i j : Γ) : atom i j = if j = i then (1 : A) else 0 := by
  by_cases h : j = i
  · simp [h]
  · rw [atom_away h,if_neg h]

theorem reg_atom (s i : Γ) : reg s (atom i : Row Γ A) = atom (s*i) := by
  ext j
  simp only [reg_apply, atom_apply, inv_mul_eq_iff_eq_mul]

theorem dagger_atom (χ : Γ →* Aˣ) (i : Γ) :
    dagger χ (atom i) = (χ i : A) • atom i⁻¹ := by
  ext j
  by_cases h : j = i⁻¹
  · subst j
    simp only [dagger_apply, inv_inv, atom_same, Pi.smul_apply, smul_eq_mul]
  · have hc : j⁻¹ ≠ i := fun he => h (by rw [← he, inv_inv])
    simp [dagger_apply,atom_away h,atom_away hc]

variable [Fintype Γ]

omit [Group Γ] in
theorem expand (x : Row Γ A) : ∑ i : Γ, x i • atom i = x := by
  ext j
  simp [Finset.sum_apply,Pi.smul_apply, atom_apply]

/-- The equivariant map out of the regular module taking the identity
basis vector to v. -/
def evalAt {M : Type*} [AddCommGroup M] [Module A M] (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) :
    Row Γ A →ₗ[A] M where
  toFun x := ∑ i : Γ, x i • ρ i v
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum,smul_smul]

variable {M : Type*} [AddCommGroup M] [Module A M]
theorem evalAt_atom (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) (i : Γ) :
    evalAt ρ v (atom i) = ρ i v := by
  simp [evalAt,atom_apply,ite_smul]

omit [DecidableEq Γ] in
theorem evalAt_equivariant (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) (x : Row Γ A) (s : Γ) :
    evalAt ρ v (reg s x) = ρ s (evalAt ρ v x) := by
  change (∑ i, (reg s x) i • ρ i v) = ρ s (∑ i, x i • ρ i v)
  rw [map_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun i => ?_)
  simp [map_mul]

/-- The dual action on the Cartier coordinate. -/
def dualReg (χ : Γ →* Aˣ) (s : Γ) (ψ : Row Γ A →ₗ[A] A) :
    Row Γ A →ₗ[A] A := (χ s : A) • (ψ.comp (reg s⁻¹))

omit [Fintype Γ] in
theorem dualReg_atom (χ : Γ →* Aˣ) (s : Γ) (ψ : Row Γ A →ₗ[A] A) :
    dualReg χ s ψ (atom 1) = ψ (dagger χ (atom s)) := by
  simp [dualReg,dagger_atom,reg_atom]

#print axioms dagger_involutive
#print axioms evalAt_equivariant
#print axioms dualReg_atom
end NewProof.Moving
end
