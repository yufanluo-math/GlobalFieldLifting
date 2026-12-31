module

public import Unconditional.BrauerRule

@[expose] public section


/-! The invariant for a constant-field character restricted to a
prime of arbitrary degree, including degrees not coprime to m. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel Normalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
  {m : ℕ} [NeZero m]

theorem scaled_cyclic (f : ZMod m →+ ZMod m) (x : Eˣ)
    (hx : ∀ g : Gal(E/F), g • x = x) :
    inv F E (brauerRead F E (fun g h => x ^ carry (f (deg F E m g)) (f (deg F E m h)))) =
      embed m ((order F x : ZMod m) * f 1) := by
  let d (i : ZMod m) := (order F x : ℚ) * (f i).val / m
  have hd (i j : ZMod m) :
      (order F (x ^ carry (f i) (f j)) : ℚ) = d i + d j - d (i+j) := by
    rw [order_pow x hx,Int.cast_mul,Int.cast_natCast]
    unfold d
    have h0 : (m : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
    rw [map_add,← add_div,← sub_div,eq_div_iff h0,← mul_add,← mul_sub,← carry_val,
      add_sub_cancel_left,mul_assoc,mul_comm (carry (f i) (f j) : ℚ)]
  have hl : (fun g h => x ^ carry (f (deg F E m g)) (f (deg F E m h))) ∈
      brauerCycles F E := by
    constructor
    · exact Moving.lc_pair ((deg_lc (F := F) (E := E) (m := m)).comp_continuous continuous_fst)
        ((deg_lc (F := F) (E := E) (m := m)).comp_continuous continuous_snd)
        (fun y z => x ^ carry (f y) (f z))
    · intro g h k
      change _ = (g • (x ^ carry (f (deg F E m h)) (f (deg F E m k)))) * _
      rw [smul_pow',hx,← pow_add,← pow_add,deg_mul,deg_mul,map_add,map_add,carry_add]
  have he := unramifiedRule F E m (fun i j => x ^ carry (f i) (f j))
    (fun i j g => by rw [smul_pow',hx]) hl d hd
  refine he.trans ?_
  have hf : (order F x : ZMod m) * f 1 = ((order F x * (f 1).val : ℤ) : ZMod m) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [hf,embed,ZMod.lift_coe]
  change _ = (order F x * (f 1).val : ℤ) • ((1 / (m:ℚ) : ℚ) : RationalCircle)
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,← mul_div_assoc,mul_one]

#print axioms scaled_cyclic
end GlobalProof.FF.Brauer
end
