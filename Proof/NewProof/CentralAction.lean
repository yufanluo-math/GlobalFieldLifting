module

public import NewProof.CentralExtension
public import Mathlib.Algebra.Group.End

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
An explicit lift of the regular action. The upper-triangular factor
set is usually not invariant under permutation of the chosen order.
Its discrepancy is symmetric with zero diagonal. The quadratic correction
below is characterized by its polarization and its values on the axes.
-/
noncomputable section
namespace NewProof.Moving
open Finset
variable {Γ A : Type*} [Group Γ] [Fintype Γ] [LinearOrder Γ] [CommRing A]
  (χ : Γ →* Aˣ) (b : Form Γ A)

structure Compatible : Prop where
  diagonal : ∀ i, b (atom i) (atom i) = 0
  equivariant : ∀ s : Γ, ∀ x y, b (reg s x) (reg s y) - b (reg s y) (reg s x) =
    (χ s : A) * (b x y - b y x)

theorem compatible_beta (ℓ : Row Γ A →ₗ[A] A)
    (h : ℓ (atom 1) = 0) (hn : ∀ x, ℓ (x + dagger χ x) = 0) :
    Compatible χ (upper (beta χ ℓ)) where
  diagonal := upper_diag _
  equivariant s x y := by
    rw [beta_commutator χ ℓ h hn,beta_commutator χ ℓ h hn,beta_equivariant]

def discrepancy (s : Γ) : Form Γ A := b.compl₁₂ (reg s) (reg s) - (χ s : A) • b
def correction (s : Γ) (x : Row Γ A) := upper (discrepancy χ b s) x x

omit [Fintype Γ] [LinearOrder Γ] in
theorem discrepancy_apply (s : Γ) (x y : Row Γ A) :
    discrepancy χ b s x y = b (reg s x) (reg s y) - (χ s : A) * b x y := rfl

theorem correction_axis (s i : Γ) (r : A) : correction χ b s (r • atom i) = 0 := by
  simp only [correction, map_smul, LinearMap.smul_apply, upper_diag, smul_zero]

variable {χ b} (h : Compatible χ b)
include h

theorem polarize (s : Γ) (x y : Row Γ A) :
    correction χ b s (x+y) =
      correction χ b s x + correction χ b s y +
        (b (reg s x) (reg s y) - (χ s : A) * b x y) := by
  have diag (i) : discrepancy χ b s (atom i) (atom i) = 0 := by
    rw [discrepancy_apply, reg_atom, h.diagonal, h.diagonal, mul_zero, sub_zero]
  have symm (i j) : discrepancy χ b s (atom j) (atom i) = discrepancy χ b s (atom i) (atom j) := by
    rw [discrepancy_apply,discrepancy_apply]
    have he := h.equivariant s (atom j) (atom i)
    rw [mul_sub] at he
    have helper (x y z w : A) (e : x-y = z-w) : x-z = y-w := by
      rw [← sub_eq_zero, show x-z-(y-w) = x-y-(z-w) by abel, e,sub_self]
    exact helper _ _ _ _ he
  have hs := symmetric_split _ diag symm x y
  rw [discrepancy_apply] at hs
  unfold correction
  rw [← hs]
  simp only [map_add, LinearMap.add_apply]
  abel

theorem correction_mul (s t : Γ) (x : Row Γ A) :
    correction χ b (s*t) x = correction χ b s (reg t x) + (χ s : A) * correction χ b t x := by
  let D (u : Row Γ A) :=
    correction χ b (s*t) u - correction χ b s (reg t u) - (χ s : A) * correction χ b t u
  have add (u v) : D (u+v) = D u + D v := by
    unfold D
    rw [map_add, polarize h, polarize h, polarize h, reg_mul, reg_mul, map_mul, Units.val_mul]
    ring
  let d := AddMonoidHom.mk' D add
  have vanishes (i : Γ) : d (x i • atom i) = 0 := by
    change D _ = _
    unfold D
    rw [map_smul, reg_atom, correction_axis, correction_axis, correction_axis,
      sub_zero, mul_zero, sub_zero]
  have hd : d x = 0 := by
    rw [← expand x, map_sum, sum_eq_zero (fun i _ => vanishes i)]
  change correction χ b (s*t) x - correction χ b s (reg t x) -
      (χ s : A) * correction χ b t x = 0 at hd
  rw [sub_eq_zero,sub_eq_iff_eq_add'] at hd
  exact hd

theorem correction_one (x : Row Γ A) : correction χ b 1 x = 0 := by
  have e := correction_mul h 1 1 x
  rw [one_mul, reg_one, map_one, Units.val_one, one_mul] at e
  exact add_left_cancel ((add_zero _).trans e).symm

omit h
variable (χ b)

def transport (s : Γ) : Central b → Central b :=
  fun u => ⟨reg s u.x, (χ s : A) * u.z + correction χ b s u.x⟩

variable {χ b}
include h

theorem transport_mul (s : Γ) (u v : Central b) :
    transport χ b s (u*v) = transport χ b s u * transport χ b s v := by
  apply Central.ext
  · exact map_add (reg s) _ _
  · change (χ s : A) * (u.z + v.z + b u.x v.x) + correction χ b s (u.x + v.x) =
      (χ s : A) * u.z + correction χ b s u.x + ((χ s : A) * v.z + correction χ b s v.x) +
      b (reg s u.x) (reg s v.x)
    rw [polarize h]
    ring

theorem transport_comp (s t : Γ) (u : Central b) :
    transport χ b (s*t) u = transport χ b s (transport χ b t u) := by
  apply Central.ext
  · exact reg_mul s t _
  · change (χ (s*t) : A) * u.z + correction χ b (s*t) u.x =
      (χ s : A) * ((χ t : A) * u.z + correction χ b t u.x) + correction χ b s (reg t u.x)
    rw [correction_mul h, map_mul, Units.val_mul]
    ring

theorem transport_one (u : Central b) : transport χ b 1 u = u := by
  apply Central.ext
  · exact reg_one _
  · change (χ 1 : A) * u.z + correction χ b 1 u.x = u.z
    rw [correction_one h, map_one, Units.val_one, one_mul, add_zero]

def Compatible.action (h : Compatible χ b) : Γ →* MulAut (Central b) where
  toFun s :=
    { toFun := transport χ b s
      invFun := transport χ b s⁻¹
      left_inv := fun u => by rw [← transport_comp h, inv_mul_cancel, transport_one h]
      right_inv := fun u => by rw [← transport_comp h, mul_inv_cancel, transport_one h]
      map_mul' := transport_mul h s }
  map_one' := MulEquiv.ext (transport_one h)
  map_mul' s t := MulEquiv.ext (transport_comp h s t)

theorem action_atom (s i : Γ) :
    h.action s ⟨atom i,0⟩ = ⟨atom (s*i),0⟩ := by
  apply Central.ext
  · exact reg_atom s i
  · change (χ s : A) * 0 + correction χ b s (atom i) = 0
    rw [mul_zero, zero_add, correction, upper_diag]

theorem action_center (s : Γ) (a : A) :
    h.action s ⟨0,a⟩ = ⟨0,(χ s : A) * a⟩ := by
  apply Central.ext
  · exact map_zero (reg s)
  · change (χ s : A) * a + correction χ b s 0 = _
    rw [correction, map_zero, add_zero]

#print axioms compatible_beta
#print axioms Compatible.action
#print axioms action_atom
#print axioms action_center
end NewProof.Moving
end
