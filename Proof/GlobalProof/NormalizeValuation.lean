module

public import GlobalProof.NormalizeCyclic

@[expose] public section


/-!
# The sign in the invariant of an unramified cyclic algebra

The local input is the definition via the valuation and the inverse
connecting map for unramified extensions, evaluated on arithmetic
Frobenius. We compute the factor set with the inhomogeneous differential.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 100000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]


def UnramifiedRule (ν : BrauerAt F E →+ RationalCircle) (m : ℕ) [NeZero m] : Prop :=
  ∀ z : ZMod m → ZMod m → Eˣ, (∀ i j, ∀ g : Gal(E/F), g • z i j = z i j) →
    (fun g h => z (deg F E m g) (deg F E m h)) ∈ brauerCycles F E →
    ∀ d : ZMod m → ℚ, (∀ i j, (order F (z i j) : ℚ) = d i + d j - d (i+j)) →
      ν (brauerRead F E (fun g h => z (deg F E m g) (deg F E m h))) =
        (d 1 : RationalCircle)

theorem order_pow (x : Eˣ) (h : ∀ g : Gal(E/F), g • x = x) (n : ℕ) :
    order F (x^n) = order F x * n := by
  have h0 : fromFixed F (x^n) = fromFixed F x ^ n := by
    apply fromFixed_eq F
    rw [Units.val_pow_eq_pow_val,map_pow,fromFixed_image F x h]
  have hn : fromFixed F x ≠ 0 := fromFixed_ne F x h
  unfold order
  rw [h0]
  clear h0
  induction n with
  | zero => simp [ord]
  | succ n ih =>
    rw [pow_succ,ord_mul (pow_ne_zero _ hn) hn,ih,Nat.cast_succ,mul_add,mul_one]

theorem carry_val (x y : ZMod m) :
    ((x+y).val : ℚ) + m * (carry x y : ℚ) = x.val + (y.val : ℚ) := by
  rw [ZMod.val_add,carry]
  exact_mod_cast Nat.mod_add_div (x.val+y.val) m

theorem UnramifiedRule.cyclic {ν : BrauerAt F E →+ RationalCircle}
    (h : UnramifiedRule ν m) (hm : m ≠ 1) : Cyclic ν m := by
  intro x hx
  let d (i : ZMod m) := (order F x : ℚ) * i.val / m
  have hd (i j : ZMod m) :
      (order F (x ^ carry i j) : ℚ) = d i + d j - d (i+j) := by
    rw [order_pow x hx,Int.cast_mul,Int.cast_natCast]
    unfold d
    have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [← add_div,← sub_div,eq_div_iff h0,← mul_add,← mul_sub,← carry_val,
      add_sub_cancel_left,mul_assoc,mul_comm (carry i j : ℚ)]
  have he := h (fun i j => x ^ carry i j)
    (fun i j g => by rw [smul_pow',hx]) (cyclic_closed m x hx) d hd
  refine he.trans ?_
  unfold d
  rw [ZMod.val_one'' hm,Nat.cast_one,mul_one,embed,ZMod.lift_coe]
  change _ = (order F x) • ((1 / (m:ℚ) : ℚ) : RationalCircle)
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,← mul_div_assoc,mul_one]

#print axioms UnramifiedRule.cyclic
end GlobalProof.FF.Normalize
end
