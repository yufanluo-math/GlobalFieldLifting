module

public import NewProof.SpecGL
public import NewProof.BlocksCharacter

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Character coordinates, with the additive group of Z/m displayed in
multiplicative notation. Specialization is summation along a chosen
block subset. The degree bound does not involve the number of blocks. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}
open NewProof.Blocks Finset
variable {E : Type} [Group E]


abbrev Vec (D : Type) (m : ℕ) := D → Multiplicative (ZMod m)

theorem periodic_pow (x : E) (hm : x^m = 1) (n : ℕ) : x^(n%m) = x^n := by
  have e : x^(n%m + m*(n/m)) = x^(n%m) := by
    rw [pow_add,pow_mul,hm,one_pow,mul_one]
  rw [Nat.mod_add_div] at e
  exact e.symm

def cyclic [NeZero m] (x : E) (hm : x^m = 1) : Multiplicative (ZMod m) →* E where
  toFun b := x ^ b.toAdd.val
  map_one' := by change x ^ (0:ZMod m).val = 1; simp
  map_mul' b c := by
    change x ^ (b.toAdd + c.toAdd).val = _
    rw [ZMod.val_add,periodic_pow x hm,pow_add]

theorem cyclic_at_one [NeZero m] (x : E) (hm : x^m = 1) :
    cyclic x hm (Multiplicative.ofAdd 1) = x := by
  change x ^ (1:ZMod m).val = x
  simp only [← Nat.cast_one (R := ZMod m),ZMod.val_natCast,periodic_pow x hm,pow_one]

def merge (m : ℕ) (D : Type) (s : Finset I) : Vec (D × I) m →* Vec D m where
  toFun b i := ∏ l ∈ s, b (i,l)
  map_one' := by ext; simp
  map_mul' b c := by ext; simp [prod_mul_distrib]

theorem merge_empty (z : Vec (D × I) m) : merge m D ∅ z = 1 := by
  funext i
  change (∏ l ∈ (∅ : Finset I), z (i,l)) = 1
  rw [prod_empty]

variable [DecidableEq D]

def axis (m : ℕ) (i : D) : Vec D m := Pi.mulSingle i (Multiplicative.ofAdd 1)

theorem merge_axis [DecidableEq I] (s : Finset I) (i : D) (b : I) :
    merge m D s (axis m (i,b)) = if b ∈ s then axis m i else 1 := by
  funext u
  change (∏ l ∈ s, axis m (i,b) (u,l)) = _
  by_cases he : u = i
  · subst u
    simp only [axis,Pi.mulSingle_apply,Prod.mk.injEq,true_and]
    rw [prod_ite_eq' s b (fun _ => Multiplicative.ofAdd (1:ZMod m))]
    split <;> simp
  · simp [axis,he,ite_apply]

omit [DecidableEq D] in
theorem read_merge [Fact p.Prime] [Fintype D] [Fintype I] (z : Vec (D × I) (p^r)) :
    Read p ((p^r-1)*Fintype.card D) (fun s => merge (p^r) D s z) := by
  apply Read.tuple
  intro i f
  have e (s : Finset I) : merge (p^r) D s z i =
      Multiplicative.ofAdd (∑ l ∈ s, (z (i,l)).toAdd) := by
    rw [ofAdd_sum]
    rfl
  simp_rw [e]
  exact character_degree r (fun l => (z (i,l)).toAdd) (f ∘ Multiplicative.ofAdd)

#print axioms cyclic
#print axioms read_merge
end NewProof.Trunc
end
