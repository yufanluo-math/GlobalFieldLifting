module

public import NewProof.MovingNumberCyclic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The scalar cochain in the cyclic formula is a cocycle

The carry in the unramified degree is an integral two-cocycle. Dividing
the associated factor set by a multiplicative coboundary preserves the
cocycle identity.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Moving.Number
variable {m : ℕ} [NeZero m] {D E : Type} [Group D] [CommGroup E] [MulDistribMulAction D E]
local notation "A" => ZMod m

theorem carry_add (x y z : A) :
    carry x y + carry (x+y) z = carry y z + carry x (y+z) := by
  have h (a b : A) : m * carry a b + (a+b).val = a.val + b.val := by
    rw [carry,ZMod.val_add,Nat.div_add_mod]
  apply Nat.mul_left_cancel (NeZero.pos m)
  rw [Nat.mul_add,Nat.mul_add]
  have e := h (x+y) z
  rw [add_assoc] at e
  have := h x y
  have := h y z
  have := h x (y+z)
  omega

def factor (f : D → E) (x y : D) : E := f x * (x • f y) / f (x*y)

theorem factor_identity (f : D → E) (x y z : D) :
    factor f x y * factor f (x*y) z = (x • factor f y z) * factor f x (y*z) := by
  simp only [factor,smul_div',smul_mul',mul_smul,mul_assoc]
  simp only [div_eq_mul_inv]
  generalize f x = a
  generalize x • f y = b
  generalize x • y • f z = c
  generalize f (x*y) = d
  generalize x • f (y*z) = e
  generalize f (x*(y*z)) = t
  rw [mul_assoc (a*b) d⁻¹,mul_assoc d c,inv_mul_cancel_left,
    mul_assoc (b*c) e⁻¹,mul_comm a e,mul_assoc e a,inv_mul_cancel_left]
  ac_rfl

theorem scalar_closed (ε : D →* Aˣ) (μ : A →+ Additive E) (inj : Function.Injective μ)
    (act : ∀ x y, x • (μ y).toMul = (μ ((ε x).val*y)).toMul)
    (u : D → A) (hu : ∀ x y, u (x*y) = u x + u y)
    (a : E) (fix : ∀ x : D, x • a = a)
    (f : D → E) (c : D → D → A)
    (he : ∀ x y, (μ (c x y)).toMul * factor f x y = a^carry (u x) (u y)) :
    Closed ε c := by
  intro x y z
  have e : (μ (c x y)).toMul * (μ (c (x*y) z)).toMul =
      (μ ((ε x).val * c y z)).toMul * (μ (c x (y*z))).toMul := by
    apply mul_right_cancel (b := factor f x y * factor f (x*y) z)
    rw [mul_mul_mul_comm,he,he,← pow_add,hu,carry_add,factor_identity]
    rw [mul_mul_mul_comm (μ _).toMul,← act,← smul_mul',he,he,smul_pow',fix,← pow_add,hu]
  have h : c x y + c (x*y) z = (ε x).val * c y z + c x (y*z) := by
    apply inj
    apply Additive.toMul.injective
    rw [map_add μ,map_add μ]
    exact e
  rw [eq_sub_iff_add_eq.mpr h]
  abel

#print axioms scalar_closed
end NewProof.Temporary.PT
end
