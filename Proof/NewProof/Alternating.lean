module
public import Mathlib.Data.Fintype.BigOperators

public import NewProof.RegularModule
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Strictly upper triangular representatives of alternating pairings.
Neither division by two nor a restriction on the exponent is needed.
-/
noncomputable section
namespace NewProof.Moving
open Finset
variable {Γ A : Type*} [CommRing A]
abbrev Form (Γ A : Type*) [CommRing A] :=
  Row Γ A →ₗ[A] Row Γ A →ₗ[A] A

section Array
variable [Fintype Γ] [DecidableEq Γ]

def array (t : Γ → Γ → A) : Form Γ A :=
  LinearMap.mk₂ A (fun x y => ∑ i, ∑ j, x i * y j * t i j)
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_assoc, Finset.mul_sum])
    (by intros; simp [mul_add, add_mul, sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring)

theorem array_entry (t : Γ → Γ → A) (i j : Γ) :
    array t (atom i) (atom j) = t i j := by
  change (∑ k, ∑ u, atom i k * atom j u * t k u) = _
  rw [Fintype.sum_eq_single i (fun k hk => by simp [atom_away hk])]
  rw [Fintype.sum_eq_single j (fun u hu => by simp [atom_away hu])]
  simp

theorem row_ext {M : Type*} [AddCommGroup M] [Module A M] {u v : Row Γ A →ₗ[A] M}
    (h : ∀ i, u (atom i) = v (atom i)) : u = v := by
  apply LinearMap.ext
  intro x
  rw [← expand x, map_sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

theorem form_ext {u v : Form Γ A} (h : ∀ i j, u (atom i) (atom j) = v (atom i) (atom j)) :
    u = v := row_ext fun i => row_ext (h i)

variable [LinearOrder Γ]

def upper (f : Form Γ A) : Form Γ A :=
  array (fun i j => if i < j then f (atom i) (atom j) else 0)

theorem upper_entry (f : Form Γ A) (i j : Γ) :
    upper f (atom i) (atom j) = if i < j then f (atom i) (atom j) else 0 :=
  array_entry _ _ _

@[simp] theorem upper_diag (f : Form Γ A) (i : Γ) : upper f (atom i) (atom i) = 0 := by
  rw [upper_entry, if_neg (lt_irrefl _)]

theorem skew_split (f : Form Γ A)
    (diag : ∀ i, f (atom i) (atom i) = 0)
    (skew : ∀ i j, f (atom j) (atom i) = -f (atom i) (atom j))
    (x y : Row Γ A) :
    upper f x y - upper f y x = f x y := by
  have eq : upper f - (upper f).flip = f := by
    apply form_ext
    intro i j
    change upper f (atom i) (atom j) - upper f (atom j) (atom i) = _
    rw [upper_entry, upper_entry]
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [if_pos lt, if_neg (not_lt_of_ge lt.le), sub_zero]
    · subst i
      simp [diag]
    · rw [if_neg (not_lt_of_ge gt.le), if_pos gt, skew i j, zero_sub, neg_neg]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq x) y

theorem symmetric_split (f : Form Γ A)
    (diag : ∀ i, f (atom i) (atom i) = 0)
    (symm : ∀ i j, f (atom j) (atom i) = f (atom i) (atom j))
    (x y : Row Γ A) :
    upper f x y + upper f y x = f x y := by
  have eq : upper f + (upper f).flip = f := by
    apply form_ext
    intro i j
    change upper f (atom i) (atom j) + upper f (atom j) (atom i) = _
    rw [upper_entry, upper_entry]
    rcases lt_trichotomy i j with lt|eq|gt
    · rw [if_pos lt, if_neg (not_lt_of_ge lt.le), add_zero]
    · subst i
      simp [diag]
    · rw [if_neg (not_lt_of_ge gt.le), if_pos gt, symm i j, zero_add]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq x) y
end Array

section Twisted
variable [Group Γ] [Fintype Γ] [DecidableEq Γ] (χ : Γ →* Aˣ) (ℓ : Row Γ A →ₗ[A] A)

/-- On basis vectors this is exactly ℓ(i† j). -/
def beta : Form Γ A := array (fun i j => (χ i : A) * ℓ (atom (i⁻¹*j)))

theorem beta_atom (i j : Γ) : beta χ ℓ (atom i) (atom j) = (χ i : A) * ℓ (atom (i⁻¹*j)) :=
  array_entry _ _ _

theorem beta_diag (h : ℓ (atom 1) = 0) (i : Γ) : beta χ ℓ (atom i) (atom i) = 0 := by
  rw [beta_atom, inv_mul_cancel, h, mul_zero]

theorem beta_skew (h : ∀ x, ℓ (x + dagger χ x) = 0) (i j : Γ) :
    beta χ ℓ (atom j) (atom i) = - beta χ ℓ (atom i) (atom j) := by
  have he := h (atom (i⁻¹*j))
  rw [dagger_atom, map_add, map_smul, smul_eq_mul, mul_inv_rev, inv_inv] at he
  rw [beta_atom, beta_atom]
  have hi := congrArg ((χ i : A) * ·) he
  rw [mul_add, ← mul_assoc (χ i : A) (χ (i⁻¹*j) : A), ← Units.val_mul, ← map_mul,
    mul_inv_cancel_left, mul_zero] at hi
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hi)

theorem beta_equivariant (s : Γ) (x y : Row Γ A) :
    beta χ ℓ (reg s x) (reg s y) = (χ s : A) * beta χ ℓ x y := by
  have h : (beta χ ℓ).compl₁₂ (reg s) (reg s) = (χ s : A) • beta χ ℓ := by
    apply form_ext
    intro i j
    change beta χ ℓ (reg s (atom i)) (reg s (atom j)) =
      (χ s : A) * beta χ ℓ (atom i) (atom j)
    rw [reg_atom, reg_atom, beta_atom, beta_atom, mul_inv_rev, mul_assoc i⁻¹,
      inv_mul_cancel_left, map_mul, Units.val_mul, mul_assoc]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

theorem beta_at_identity (x : Row Γ A) : beta χ ℓ (atom 1) x = ℓ x := by
  have h : beta χ ℓ (atom 1) = ℓ := row_ext fun i => by simp [beta_atom]
  rw [h]

variable [LinearOrder Γ]

theorem beta_commutator (h : ℓ (atom 1) = 0) (hn : ∀ x, ℓ (x + dagger χ x) = 0)
    (x y : Row Γ A) :
    upper (beta χ ℓ) x y - upper (beta χ ℓ) y x = beta χ ℓ x y :=
  skew_split _ (beta_diag χ ℓ h) (beta_skew χ ℓ hn) _ _

theorem beta_alternating (h : ℓ (atom 1) = 0) (hn : ∀ x, ℓ (x + dagger χ x) = 0)
    (x : Row Γ A) :
    beta χ ℓ x x = 0 := by
  rw [← beta_commutator χ ℓ h hn, sub_self]

#print axioms beta_commutator
#print axioms beta_equivariant
#print axioms beta_alternating
end Twisted
end NewProof.Moving
end
