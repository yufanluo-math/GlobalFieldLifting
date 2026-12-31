module

public import Unconditional.BrauerPull
public import Unconditional.BrauerStabilizerCard

@[expose] public section


/-! The sum of conjugates of a prime is the pullback of its image prime
multiplied by the order of the stabilizer. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 7600
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000

variable {k K E : Type} [Field k] [Field K] [Algebra k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E]
local notation "G" => Gal(E/K)

def normDiv (K : Type) [Field K] [Algebra k K] [Algebra K E] [IsScalarTower k K E]
    [FiniteDimensional K E] : Divisor k E →+ Divisor k E :=
  ∑ g : Gal(E/K), move g

theorem normDiv_def (D : Divisor k E) : normDiv K D = ∑ g : G, move g D := by
  rw [normDiv,AddMonoidHom.finsetSum_apply]

theorem normDiv_move (g : G) (D : Divisor k E) : normDiv K (move g D) = normDiv K D := by
  rw [normDiv_def,normDiv_def]
  apply Fintype.sum_bijective (fun h : G => h*g) (Group.mulRight_bijective g)
  exact fun h => (move_mul h g D).symm

theorem move_normDiv (g : G) (D : Divisor k E) : move g (normDiv K D) = normDiv K D := by
  rw [normDiv_def,map_sum]
  apply Fintype.sum_bijective (fun h : G => g*h) (Group.mulLeft_bijective g)
  exact fun h => (move_mul g h D).symm

theorem normDiv_nonneg {D : Divisor k E} (h : 0 ≤ D) : 0 ≤ normDiv K D := by
  rw [normDiv_def]
  exact Finset.sum_nonneg (fun g _ => move_nonneg g h)

theorem normDiv_positive {D : Divisor k E} (h : 0 ≤ D) (hn : D ≠ 0) : normDiv K D ≠ 0 := by
  intro hz
  have ht : D ≤ normDiv K D := by
    rw [normDiv_def]
    exact (move_id (K:=K) D).symm.le.trans (Finset.single_le_sum
      (fun g _ => move_nonneg g h) (Finset.mem_univ 1))
  exact hn (le_antisymm (hz ▸ ht) h)

variable [IsFunctionField k E]

theorem normDiv_divisor (x : E) (hx : x ≠ 0) :
    normDiv K (divisor x : Divisor k E) = divisor (∏ g : G, g x) := by
  have product (s : Finset G) :
      (∑ g ∈ s, move g (divisor x : Divisor k E)) = divisor (∏ g ∈ s, g x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert g s hg ih =>
      rw [Finset.sum_insert hg,Finset.prod_insert hg,divisor_mul ((map_ne_zero g).mpr hx)
        (Finset.prod_ne_zero_iff.mpr (fun t _ => (map_ne_zero t).mpr hx)),move_divisor,ih]
  rw [normDiv_def,product]

variable [Finite k] [Infinite K] [IsGalois K E]
open ConstantExtension

theorem normDiv_prime (w : Place k E) :
    normDiv K (Finsupp.single w (1 : ℤ)) =
      pull E (Finsupp.single (below K w) (Nat.card (stabilizer (K:=K) w) : ℤ)) := by
  let P : Divisor k E := Finsupp.single w 1
  ext u
  rw [pull_apply]
  by_cases h : below K w = below K u
  · obtain ⟨g,hg⟩ := orbit_of_below K w u h
    rw [← h,Finsupp.single_eq_same,← hg,← move_apply,move_normDiv,normDiv_def,Finsupp.finsetSum_apply]
    let S : Subgroup G := stabilizer w
    have e (t : G) : move t P w = if t ∈ S then 1 else 0 := by
      rw [move_apply]
      by_cases ht : t ∈ S
      · rw [if_pos ht,show turn t w = w from ht]
        exact Finsupp.single_eq_same
      · rw [if_neg ht]
        exact Finsupp.single_eq_of_ne (show turn t w ≠ w from ht)
    change (∑ t : G, move t P w) = (Nat.card S : ℤ)
    simp only [e,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    congr 1
    change _ = Nat.card (S : Set G)
    rw [Nat.card_coe_set_eq,← Set.ncard_coe_finset]
    congr 1
    ext t
    simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h),normDiv_def,Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [move_apply,Finsupp.single_eq_of_ne]
    exact fun ht => h (by rw [← ht,below_turn])

#print axioms normDiv_divisor
#print axioms normDiv_prime
end GlobalProof.FF.Brauer
end
