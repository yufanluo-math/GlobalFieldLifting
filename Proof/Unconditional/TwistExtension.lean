module

public import Unconditional.ShapiroPair

@[expose] public section


/-!
# The extension defined by a dual one-cocycle

Write U for the p-power roots of unity with the cyclotomic action,
regarded as a ℤ-module. A crossed homomorphism into the Cartier dual
of T gives an extension of T by U. The underlying additive group is
the product, with the second coordinate modified by the evaluation
of the crossed homomorphism.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
set_option maxHeartbeats 1350000
set_option maxRecDepth 13500
set_option synthInstance.maxHeartbeats 145000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ} (cχ : Continuous χ)
    {T B : Selmer.Action ℤ Q} (e : FiniteDual T B χ j) (y : B.cycles)

abbrev unit (cχ : Continuous χ) (j : ℕ) : Selmer.Action ℤ Q where
  M := ModuleCat.of ℤ (ZMod (p^j))
  act := {
    toFun := fun g =>
      ((Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)).act g).restrictScalars ℤ
    map_one' := LinearEquiv.ext fun x => by
      change PadicInt.toZModPow j (χ 1).val * x = x
      rw [map_one,Units.val_one,map_one,one_mul]
    map_mul' := fun g h => LinearEquiv.ext fun x => by
      change PadicInt.toZModPow j (χ (g*h)).val * x =
        PadicInt.toZModPow j (χ g).val * (PadicInt.toZModPow j (χ h).val * x)
      rw [map_mul,Units.val_mul,map_mul,mul_assoc] }
  lc := (Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)).lc

local notation "U" => unit cχ j
local notation "N₀" => ZMod (p^j)
local notation "X₀" => T.M × ZMod (p^j)

theorem pair_add (x : T.M) (b b' : B.M) :
    Shapiro.value e x (b+b') = Shapiro.value e x b + Shapiro.value e x b' := by
  apply embed_inj
  rw [map_add,read_value,read_value,read_value,map_add]

theorem pair_zero (x : T.M) : Shapiro.value e x 0 = 0 := by
  apply embed_inj
  rw [read_value,map_zero,map_zero]

theorem zero_pair (b : B.M) : Shapiro.value e 0 b = 0 := by
  apply embed_inj
  rw [read_value,map_zero,map_zero]
  rfl

def op (g : Q) : (X₀) →ₗ[ℤ] (X₀) :=
  asLinear (M := X₀) (N := X₀) (AddMonoidHom.mk'
    (fun z => (T.act g z.1,(U).act g z.2 + Shapiro.value e (T.act g z.1) (y.val g)))
    (by
      intro a b
      apply Prod.ext
      · exact map_add (T.act g) _ _
      change (U).act g (a.2 + b.2) + Shapiro.value e (T.act g (a.1 + b.1)) (y.val g) =
        (U).act g a.2 + Shapiro.value e (T.act g a.1) (y.val g) +
        ((U).act g b.2 + Shapiro.value e (T.act g b.1) (y.val g))
      rw [map_add,map_add,value_add]
      abel))

theorem op_one (z : X₀) : op cχ e y 1 z = z := by
  change (T.act 1 z.1,(U).act 1 z.2 + Shapiro.value e (T.act 1 z.1) (y.val 1)) = z
  rw [map_one,map_one,Inflation.cycle_one,pair_zero,add_zero]
  rfl

theorem op_mul (g h : Q) (z : X₀) : op cχ e y (g*h) z = op cχ e y g (op cχ e y h z) := by
  apply Prod.ext
  · change T.act (g*h) z.1 = T.act g (T.act h z.1)
    rw [map_mul,LinearEquiv.mul_apply]
  change (U).act (g*h) z.2 + Shapiro.value e (T.act (g*h) z.1) (y.val (g*h)) =
    (U).act g ((U).act h z.2 + Shapiro.value e (T.act h z.1) (y.val h)) +
    Shapiro.value e (T.act g (T.act h z.1)) (y.val g)
  rw [map_mul,map_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    y.property.2,pair_add,value_g,map_add,add_assoc,add_comm (Shapiro.value e _ (y.val g))]
  rfl

def equiv (g : Q) : (X₀) ≃ₗ[ℤ] (X₀) :=
  LinearEquiv.ofLinearMap (op cχ e y g) (op cχ e y g⁻¹)
    (LinearMap.ext (fun z => by
      change op cχ e y g (op cχ e y g⁻¹ z) = z
      rw [← op_mul,mul_inv_cancel,op_one]))
    (LinearMap.ext (fun z => by
      change op cχ e y g⁻¹ (op cχ e y g z) = z
      rw [← op_mul,inv_mul_cancel,op_one]))

abbrev extension : Selmer.Action ℤ Q where
  M := ModuleCat.of ℤ (X₀)
  act := {
    toFun := equiv cχ e y
    map_one' := LinearEquiv.ext (op_one cχ e y)
    map_mul' g h := LinearEquiv.ext (op_mul cχ e y g h) }
  lc z := by
    have ly : IsLocallyConstant y.val := y.property.1
    exact (T.lc z.1).prodMk (((U).lc z.2).add
      (((T.lc z.1).prodMk ly).comp (fun w => Shapiro.value e w.1 w.2)))

local notation "A" => extension cχ e y

def incl : (U).Hom (A) where
  map := LinearMap.inr ℤ T.M (N₀)
  equiv g x := by
    change (0,(U).act g x) = (T.act g 0,(U).act g x + Shapiro.value e (T.act g 0) (y.val g))
    rw [map_zero,zero_pair,add_zero]

theorem ext_finite : Finite (A).M := by
  haveI := e.finiteT
  exact inferInstanceAs (Finite (X₀))

theorem ext_kill : ∀ x : (A).M, p^j • x = 0 := by
  rintro ⟨x,a⟩
  exact Prod.ext (e.torsionT x) (show p^j • (a : N₀) = 0 from by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul])

#print axioms incl
#print axioms ext_finite
#print axioms ext_kill
end GlobalProof.FF.Twist
end
