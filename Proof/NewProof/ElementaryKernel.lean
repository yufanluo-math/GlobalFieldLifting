module

public import NewProof.MovingTwist
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Coordinate-free additive kernels. Their vector space structure and
the representations by conjugation are constructed from the group laws. -/
noncomputable section
namespace NewProof.Moving
variable {E Γ : Type} [Group E] [Group Γ] {N : Subgroup E} {p : ℕ}

structure Elementary (N : Subgroup E) (p : ℕ) : Prop where
  commute : ∀ x ∈ N, ∀ y ∈ N, x*y = y*x
  exponent : ∀ x ∈ N, x^p = 1

namespace Elementary
variable (h : Elementary N p)

def Carrier (_h : Elementary N p) := Additive N

instance : AddCommGroup h.Carrier := by
  change AddCommGroup (Additive N)
  exact { (inferInstance : AddGroup (Additive N)) with
    add_comm := fun x y => Subtype.ext (h.commute x.toMul x.toMul.property y.toMul y.toMul.property) }

def inc (x : h.Carrier) : E := ((show Additive N from x).toMul : E)

theorem injective : Function.Injective h.inc := by
  intro a b e
  apply Additive.toMul.injective
  exact Subtype.ext e

theorem killed (x : h.Carrier) : p • x = 0 := by
  apply h.injective
  have eq (n : ℕ) : h.inc (n • x) = h.inc x ^ n := by
    induction n with
    | zero => rw [zero_smul,pow_zero]; rfl
    | succ n ih =>
      rw [succ_nsmul,pow_succ]
      exact congrArg (· * h.inc x) ih
  exact (eq p).trans (h.exponent _ (show Additive N from x).toMul.property)

instance : Module (ZMod p) h.Carrier := AddCommGroup.zmodModule h.killed
instance [Finite E] : Finite h.Carrier := Finite.of_injective _ h.injective

def kernel : Kernel h.Carrier N where
  inc := h.inc
  add _ _ := rfl
  mem x := (show Additive N from x).toMul.property
  onto x hx := ⟨Additive.ofMul ⟨x,hx⟩,rfl⟩
  inj := h.injective

end Elementary

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M] (ι : Kernel M N)

theorem Kernel.action [N.Normal] (D : Γ →* E) :
    ∃ ρ : Γ →* (M ≃ₗ[ZMod p] M), ∀ g v, ι.inc (ρ g v) = D g * ι.inc v * (D g)⁻¹ := by
  have nm : N.Normal := inferInstance
  choose f hf using fun g v => ι.onto _ (nm.conj_mem _ (ι.mem v) (D g))
  let a (g : Γ) : M →+ M :=
    { toFun := f g
      map_zero' := ι.inj (by rw [hf,ι.zero,mul_one,mul_inv_cancel])
      map_add' := fun x y => ι.inj (by rw [hf,ι.add,ι.add,hf,hf]; simp [mul_assoc]) }
  have mul (g h : Γ) (x : M) : f (g*h) x = f g (f h x) := by
    apply ι.inj
    rw [hf,hf,hf,map_mul,mul_inv_rev]
    simp [mul_assoc]
  have one (x : M) : f 1 x = x := ι.inj (by simp [hf])
  let u (g : Γ) : M ≃ₗ[ZMod p] M :=
    { (a g).toZModLinearMap p with
      invFun := f g⁻¹
      left_inv := fun x => (mul g⁻¹ g x).symm.trans (by rw [inv_mul_cancel,one])
      right_inv := fun x => (mul g g⁻¹ x).symm.trans (by rw [mul_inv_cancel,one]) }
  exact ⟨{ toFun := u
           map_one' := LinearEquiv.ext one
           map_mul' := fun g h => LinearEquiv.ext (mul g h) },hf⟩

#print axioms Elementary.kernel
#print axioms Kernel.action
end NewProof.Moving
end
