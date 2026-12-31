module

public import NewProof.BlocksNonzero
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Nilpotence of translation on functions on ℤ/pʳ, with the
difference operators and the coefficient field kept separate. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}

variable {p m : ℕ}
local notation "Cp" => ZMod p
local notation "Cm" => ZMod m
local notation "Op" => Module.End Cp (Cm → Cp)


def translate (a : Cm) : Op where
  toFun f x := f (x+a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diff (m p : ℕ) : Module.End (ZMod p) (ZMod m → ZMod p) := translate 1 - 1

theorem translate_pow (n : ℕ) : (translate (1 : Cm) : Op) ^ n = translate (n : Cm) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro f
    funext x
    simp [translate]
  | succ n ih =>
    rw [pow_succ,ih]
    apply LinearMap.ext
    intro f
    funext x
    simp [translate,add_assoc]

theorem diff_nilpotent [Fact p.Prime] (r : ℕ) :
    diff (p^r) p ^ (p^r) = 0 := by
  let T : Module.End Cp (ZMod (p^r) → Cp) := translate 1
  have e := congrArg (Polynomial.aeval T)
    (sub_pow_char_pow (Polynomial.X : Polynomial Cp) 1 r (p := p))
  simp only [map_pow,map_sub,Polynomial.aeval_X,map_one,one_pow] at e
  change (T-1) ^ (p^r) = 0
  rw [e,show T ^ (p^r) = 1 by
    unfold T
    rw [translate_pow,ZMod.natCast_self]
    apply LinearMap.ext
    intro f
    funext x
    simp [translate],sub_self]

theorem translate_fixed [NeZero m] (f : Cm → Cp) (h : diff m p f = 0) (x : Cm) :
    translate x f = f := by
  have eq : translate 1 f = f :=
    sub_eq_zero.mp (show translate 1 f - f = 0 from h)
  have aux (n : ℕ) : ((translate (1 : Cm) : Op)^n) f = f := by
    induction n with
    | zero => rw [pow_zero,Module.End.one_apply]
    | succ n ih => rw [pow_succ,Module.End.mul_apply,eq,ih]
  have e := aux x.val
  rwa [translate_pow,ZMod.natCast_zmod_val] at e

theorem difference_lower [NeZero m] (f : Cm → Cp) (h : (diff m p ^ (d+1)) f = 0)
    (a : Cm) : (diff m p ^ d) (translate a f - f) = 0 := by
  have commute : Commute (diff m p) (translate a) := by
    change diff m p * translate a = translate a * diff m p
    apply LinearMap.ext
    intro u
    funext x
    simp [diff,translate,add_right_comm]
  rw [pow_succ',Module.End.mul_apply] at h
  have e := translate_fixed _ h a
  rw [map_sub,← Module.End.mul_apply,(commute.pow_left d).eq,Module.End.mul_apply,e,sub_self]

#print axioms diff_nilpotent
#print axioms difference_lower
end NewProof.Blocks
end
