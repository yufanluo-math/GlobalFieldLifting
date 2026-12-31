module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.Index

@[expose] public section


/-! At every finite level a unit of exact principal-unit depth generates
the whole corresponding congruence kernel. -/

noncomputable section

namespace GlobalProof.OC.FinitePrincipalUnitGeneration

variable (p : ℕ) [Fact p.Prime]

def reduceUnits (m n : ℕ) : (ZMod (p ^ (n + m)))ˣ →* (ZMod (p ^ m))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (Nat.le_add_left m n))

/-- The group at depth `m` modulo depth `n+m` has order `p^n`. -/
theorem card_reduction_kernel (m n : ℕ) (hm : 0 < m) :
    Nat.card (reduceUnits p m n).ker = p ^ n := by
  classical
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ (n + m)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hsurj : Function.Surjective (reduceUnits p m n) := ZMod.unitsMap_surjective _
  have hcard := (reduceUnits p m n).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod (p ^ m))ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ (n + m)))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hm, Nat.totient_prime_pow hp (by omega : 0 < n + m),
    show n + m - 1 = n + (m - 1) by omega] at hcard
  have hprod : p ^ (n + (m - 1)) * (p - 1) = p ^ n * (p ^ (m - 1) * (p - 1)) := by
    rw [pow_add, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) (hcard.trans hprod)

/-- The residue of a unit with exact base depth `m` generates the full
congruence kernel at each finite level, including at the prime two. -/
theorem zpowers_eq_reduction_kernel (m n : ℕ) (hm : 0 < m) (hpm : m + 2 ≤ p * m)
    (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) (z : (ZMod (p ^ (n + m)))ˣ)
    (hz : (z : ZMod (p ^ (n + m))) = 1 + p ^ m * a) :
    Subgroup.zpowers z = (reduceUnits p m n).ker := by
  have hp : p.Prime := Fact.out
  have hzker : z ∈ (reduceUnits p m n).ker := by
    change reduceUnits p m n z = 1
    apply Units.ext
    change ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m n)) (ZMod (p ^ m)) (z : ZMod (p ^ (n + m))) = 1
    rw [hz, map_add, map_one, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self,
      zero_mul, add_zero]
  have horder : orderOf z = p ^ n := by
    rw [← orderOf_injective _ Units.coeHom_injective z, Units.coeHom_apply, hz]
    exact ZMod.orderOf_one_add_mul_prime_pow hp m hm.ne' hpm a ha n
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hzker)
  rw [card_reduction_kernel p m n hm, Nat.card_zpowers, horder]

#print axioms card_reduction_kernel
#print axioms zpowers_eq_reduction_kernel

end GlobalProof.OC.FinitePrincipalUnitGeneration
