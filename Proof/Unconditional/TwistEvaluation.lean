module

public import Unconditional.TwistExtension

@[expose] public section


/-!
# Evaluation at a partial product

For g in the group, evaluate a vector of the extension against the
one-cocycle at g, and subtract its cyclotomic coordinate. Evaluation
at gh has two useful expressions, depending on whether the vector
already carries the action of g. They compute both differentials in
the compact cup product.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ)
    {T B : Selmer.Action ℤ Q} (e : FiniteDual T B χ j) (y : B.cycles)
local notation "U" => unit cχ j
local notation "A" => extension cχ e y
local notation "N" => ZMod (p^j)

def eval (g : Q) : (A).M →+ (N) :=
  AddMonoidHom.mk' (fun z => Shapiro.value e z.1 (y.val g) - z.2)
    (by
      intro x z
      change Shapiro.value e (x.1 + z.1) (y.val g) - (x.2 + z.2) =
        Shapiro.value e x.1 (y.val g) - x.2 + (Shapiro.value e z.1 (y.val g) - z.2)
      rw [value_add]
      abel)

theorem eval_apply (g : Q) (z : (A).M) :
    eval cχ e y g z = Shapiro.value e z.1 (y.val g) - z.2 := rfl

theorem eval_incl (g : Q) (u : (U).M) :
    eval cχ e y g ((incl cχ e y).map u) = -u := by
  change Shapiro.value e 0 (y.val g) - u = -u
  rw [zero_pair,zero_sub]

theorem eval_action (g h : Q) (z : (A).M) :
    eval cχ e y (g*h) ((A).act g z) = PadicInt.toZModPow j (χ g).val * eval cχ e y h z := by
  change Shapiro.value e (T.act g z.1) (y.val (g*h)) -
    (PadicInt.toZModPow j (χ g).val * z.2 + Shapiro.value e (T.act g z.1) (y.val g)) =
    PadicInt.toZModPow j (χ g).val * (Shapiro.value e z.1 (y.val h) - z.2)
  rw [y.property.2,pair_add,value_g,mul_sub]
  abel

theorem eval_mul (g h : Q) (z : (A).M) :
    eval cχ e y (g*h) z = eval cχ e y g z +
      Shapiro.value e z.1 (B.act g (y.val h)) := by
  rw [eval_apply,eval_apply,y.property.2,pair_add]
  abel

theorem eval_lc {X : Type} [TopologicalSpace X] {d : X → Q} (hd : Continuous d)
    {z : X → (A).M} (hz : IsLocallyConstant z) :
    IsLocallyConstant (fun x => eval cχ e y (d x) (z x)) :=
  (hz.prodMk (y.property.1.comp_continuous hd)).comp
    (fun t => Shapiro.value e t.1.1 t.2 - t.1.2)

theorem eval_cocycle (z : (A).Z2) (g h k : Q) :
    PadicInt.toZModPow j (χ g).val * eval cχ e y (h*k) (z.val h k) - eval cχ e y (g*h*k) (z.val (g*h) k)
      + eval cχ e y (g*(h*k)) (z.val g (h*k)) - eval cχ e y (g*h) (z.val g h) =
    Shapiro.value e (z.val g h).1 (B.act (g*h) (y.val k)) := by
  have t := congrArg (eval cχ e y (g*h*k)) (z.property.2 g h k)
  rw [map_add,map_add,eval_mul cχ e y (g*h) k (z.val g h),mul_assoc,
    eval_action] at t
  rw [mul_assoc,eq_sub_of_add_eq t.symm]
  abel

#print axioms eval_cocycle
end GlobalProof.FF.Twist
end
