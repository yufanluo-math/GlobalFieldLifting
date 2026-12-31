module

public import NewProof.SelmerScalarCup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One compatible scalar coordinate at every exponent

Identify a/pʲ with ζⱼ^a. This only uses the additive subgroup of
ℚ/ℤ killed by some power of p. The definition is extended by 1
off that subgroup.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 7800
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 62000
variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E]
  (ζ : ℕ → E) (hz : ∀ j, IsPrimitiveRoot (ζ j) (p^j)) (hc : ∀ j, ζ (j+1)^p = ζ j)


lemma embed_nat {m : ℕ} [NeZero m] (a : ℕ) :
    embed m (a : ZMod m) = (((a : ℚ) / (m : ℚ)) : RationalCircle) := by
  rw [← Int.cast_natCast,embed,ZMod.lift_coe]
  change (a : ℤ) • ((1 / (m:ℚ) : ℚ) : RationalCircle) = _
  rw [← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_natCast,← mul_div_assoc,mul_one]

lemma embed_raise (j k : ℕ) (a : ZMod (p^j)) :
    embed (p^(j+k)) ((a.val * p^k : ℕ) : ZMod (p^(j+k))) = embed (p^j) a := by
  have h := embed_nat (m := p^j) a.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h,embed_nat,pow_add,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right]
  exact_mod_cast (NeZero.ne (p^k))

include hc in
omit [Fact p.Prime] in
lemma primitive_raise (j k : ℕ) : (ζ (j+k))^(p^k) = ζ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,pow_succ',pow_mul,hc,ih]

include hz hc in
lemma compatible_value {j k : ℕ} (a : ZMod (p^j)) (b : ZMod (p^k))
    (h : embed (p^j) a = embed (p^k) b) : (ζ j)^a.val = (ζ k)^b.val := by
  wlog le : j ≤ k
  · exact (this ζ hz hc b a h.symm (by omega)).symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  have he : ((a.val*p^k : ℕ) : ZMod (p^(j+k))) = b :=
    embed_inj _ ((embed_raise j k a).trans h)
  rw [← he,ZMod.val_natCast,← primitive_raise ζ hc j k,← pow_mul,mul_comm (p^k)]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (hz (j+k)).pow_eq_one).symm

def rootCoordinate (p : ℕ) [Fact p.Prime] (z : ℕ → E) (x : RationalCircle) : E := by
  classical
  exact if h : ∃ j : ℕ, ∃ a : ZMod (p^j), embed (p^j) a = x then
    z h.choose ^ h.choose_spec.choose.val else 1

include hz hc in
lemma rootCoordinate_embed (j : ℕ) (a : ZMod (p^j)) :
    rootCoordinate p ζ (embed (p^j) a) = (ζ j)^a.val := by
  have h : ∃ i : ℕ, ∃ b : ZMod (p^i), embed (p^i) b = embed (p^j) a := ⟨j,a,rfl⟩
  rw [rootCoordinate,dif_pos h]
  exact compatible_value ζ hz hc _ _ h.choose_spec.choose_spec

include hz hc in
lemma rootCoordinate_killed (j : ℕ) {x : RationalCircle} (hx : p^j • x = 0) :
    rootCoordinate p ζ x ^ (p^j) = 1 := by
  obtain ⟨a,rfl⟩ := embed_range hx
  rw [rootCoordinate_embed ζ hz hc,pow_right_comm,(hz j).pow_eq_one,one_pow]

include hz hc in
lemma rootCoordinate_scale (j n : ℕ) {x : RationalCircle} (hx : p^j • x = 0) :
    rootCoordinate p ζ (n • x) = rootCoordinate p ζ x ^ n := by
  obtain ⟨a,rfl⟩ := embed_range hx
  have h : n • a = ((a.val*n : ℕ) : ZMod (p^j)) := by
    rw [nsmul_eq_mul,Nat.cast_mul,ZMod.natCast_zmod_val,mul_comm]
  rw [← map_nsmul,h,rootCoordinate_embed ζ hz hc,rootCoordinate_embed ζ hz hc,
    ZMod.val_natCast,← pow_mul]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (hz j).pow_eq_one

include hz hc in
lemma rootCoordinate_add (j : ℕ) {x y : RationalCircle} (hx : p^j • x = 0) (hy : p^j • y = 0) :
    rootCoordinate p ζ (x+y) = rootCoordinate p ζ x * rootCoordinate p ζ y := by
  obtain ⟨a,rfl⟩ := embed_range hx
  obtain ⟨b,rfl⟩ := embed_range hy
  have h : a + b = ((a.val+b.val : ℕ) : ZMod (p^j)) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [← map_add,h,rootCoordinate_embed ζ hz hc,rootCoordinate_embed ζ hz hc,
    rootCoordinate_embed ζ hz hc,ZMod.val_natCast,← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (hz j).pow_eq_one

#print axioms rootCoordinate_embed
end NewProof.Selmer.Standard
