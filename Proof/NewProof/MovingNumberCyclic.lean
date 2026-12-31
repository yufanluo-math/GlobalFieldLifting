module

public import NewProof.MovingNumberDegree

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local invariant of an unramified cyclic algebra

The exponent in the factor set is the carry in addition of the two
Frobenius degrees modulo m. The change of section is an arbitrary
continuous cochain in the multiplicative group of the algebraic closure.
-/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}

open Inertia GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable {ζ : AlgebraicClosure K} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
  {inv : Invariants (M.sites Ω) m} [NeZero m]


def carry (x y : ZMod m) : ℕ := (x.val + y.val) / m

theorem carry_eq (x y : ZMod m) (d : ℤ)
    (h : (x.val:ℤ) + y.val - (x+y).val = (m:ℤ)*d) : d = (carry x y:ℤ) := by
  apply mul_left_cancel₀ (show (m:ℤ) ≠ 0 by exact_mod_cast NeZero.ne m)
  rw [← h,ZMod.val_add,sub_eq_iff_eq_add,carry]
  exact_mod_cast (Nat.mod_add_div (x.val + y.val) m).symm.trans (Nat.add_comm _ _)

/-- The usual cyclic algebra normalization at the actual embedding.
The value on a scalar cochain whose image in the multiplicative group
is cohomologous to the cyclic factor set is the additive valuation of
its parameter, in the identification (1/m)ℤ/ℤ ≃ ℤ/m. -/
def CyclicLaw (M : Orientation K) (p : ℕ) (ζ : AlgebraicClosure K)
    (inv : Invariants (M.sites Ω) m) : Prop :=
  ∀ (v : FinPlace K), ¬ Above p v → ∀ (i : FinEmbedding Ω v) (z : ℤ),
    let r := Branch.finite v i z
    let e := M.finiteEquiv v i z
    ∀ a : v.adicCompletion K, a ≠ 0 →
    ∀ f : FinGroup v → (Closure v)ˣ, IsLocallyConstant f →
    ∀ c : (M.sites Ω).decomp r → (M.sites Ω).decomp r → ZMod m,
      IsLocallyConstant (Function.uncurry c) →
      (∀ x y : FinGroup v, (origin v i ζ)^(c (e x) (e y)).val *
        ((f x).val * x (f y).val / (f (x*y)).val) =
         (algebraMap (v.adicCompletion K) (Closure v) a)^
           (carry (degree m v x) (degree m v y))) →
        inv r c = ((-WithZero.log (Valued.v a) : ℤ) : ZMod m)

variable (hz : IsPrimitiveRoot ζ m) (law : CyclicLaw M p ζ inv)
  (v : FinPlace K) (hv : ¬ Above p v) (i : FinEmbedding Ω v) (z : ℤ)

abbrev localDegree (m : ℕ) [NeZero m] (M : Orientation K)
    (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :=
  degree m v ∘ (M.finiteEquiv v i z).symm

theorem degree_read (x : FinGroup v) :
    localDegree m M v i z (M.finiteEquiv v i z x) = degree m v x := by
  rw [localDegree,Function.comp_apply,MulEquiv.symm_apply_apply]

include law hv in
omit [Fact p.Prime] in
theorem cyclic (a : (Closure v)ˣ) (ha : ∀ x : FinGroup v, x • a = a)
    (d : (M.sites Ω).decomp (.finite v i z) → (M.sites Ω).decomp (.finite v i z) → ℤ)
    (hd : ∀ x y, Diagonal.liftInt (localDegree m M v i z) x +
      Diagonal.liftInt (localDegree m M v i z) y -
      Diagonal.liftInt (localDegree m M v i z) (x*y) = (m:ℤ)*d x y)
    (f : (M.sites Ω).decomp (.finite v i z) → (Closure v)ˣ) (hf : IsLocallyConstant f)
    (c : (M.sites Ω).decomp (.finite v i z) → (M.sites Ω).decomp (.finite v i z) → ZMod m)
    (hc : IsLocallyConstant (Function.uncurry c))
    (eq : ∀ x y, (roots (hz.map_of_injective (origin v i).injective) (c x y)).toMul *
      (f x * ((M.finiteEquiv v i z).symm x • f y) / f (x*y)) = a^d x y) :
    inv (.finite v i z) c = (localOrder v a : ZMod m) := by
  let e := M.finiteEquiv v i z
  apply law v hv i z (localBase v a) (localBase_ne v a ha) (f ∘ e)
    (hf.comp_continuous (M.continuous_finiteEquiv v i z)) c hc
  intro x y
  have t := hd (e x) (e y)
  simp only [Diagonal.liftInt,← map_mul,e,degree_read,degree_mul] at t
  have b := congrArg Units.val (eq (e x) (e y))
  rw [Units.val_mul,roots_val,Units.val_div_eq_div_val,Units.val_mul,
    Units.val_zpow_eq_zpow_val,carry_eq _ _ _ t,zpow_natCast,← map_mul] at b
  rw [localBase_fixed v a ha]
  simp only [e,MulEquiv.symm_apply_apply,AlgEquiv.smul_units_def,Units.coe_map,
    MonoidHom.coe_coe] at b
  exact b

#print axioms cyclic
end NewProof.Moving.Number
