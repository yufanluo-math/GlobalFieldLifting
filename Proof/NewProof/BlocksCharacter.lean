module

public import NewProof.BlocksDifference

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The bound pʳ−1 for any scalar reading of a sum of selected characters
is uniform in the number of blocks. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}

variable {p m : ℕ}
local notation "Cp" => ZMod p
local notation "Cm" => ZMod m
local notation "Op" => Module.End Cp (Cm → Cp)


def bit [DecidableEq I] (R : Type*) [Zero R] [One R] (i : I) (s : Finset I) : R :=
  if i ∈ s then 1 else 0

theorem bit_low [DecidableEq I] (R : Type*) [AddCommMonoid R] [One R] (i : I) :
    Low 1 (bit R i) := by
  apply Low.piece {i} _ (by simp)
  intro x y h
  simp [bit,h i (mem_singleton_self _)]

theorem diff_degree [NeZero m] [DecidableEq I] (a : I → Cm) (f : Cm → Cp)
    (h : (diff m p ^ (d+1)) f = 0) (u : Finset I) :
    Low d (fun s => f (∑ i ∈ u, if i ∈ s then a i else 0)) := by
  induction d generalizing f u with
  | zero =>
    rw [zero_add,pow_one] at h
    have eq (x : Cm) : f x = f 0 := by
      have z := congrFun (translate_fixed f h x) 0
      simpa [translate] using z
    simp only [eq]
    exact Low.const _
  | succ d ih =>
    induction u using Finset.induction_on with
    | empty => simp only [sum_empty]; exact Low.const _
    | @insert j t hj ht =>
      let k := translate (a j) f - f
      have step : Low d (fun s => k (∑ i ∈ t, if i ∈ s then a i else 0)) :=
        ih k (difference_lower f h _) t
      have add := ht.add (step.mul (bit_low Cp j))
      have eq (s : Finset I) : f (∑ i ∈ insert j t, if i ∈ s then a i else 0) =
          f (∑ i ∈ t, if i ∈ s then a i else 0) +
          k (∑ i ∈ t, if i ∈ s then a i else 0) * bit Cp j s := by
        rw [sum_insert hj]
        by_cases hj' : j ∈ s
        · simp [bit,hj',k,translate,add_comm (a j)]
        · simp [bit,hj']
      simp_rw [eq]
      exact add

theorem character_degree [Fact p.Prime] [Fintype I] (r : ℕ)
    (a : I → ZMod (p^r)) (f : ZMod (p^r) → Cp) :
    Low (p^r - 1) (fun s => f (∑ i ∈ s, a i)) := by
  classical
  have ht : (diff (p^r) p ^ (p^r-1+1)) f = 0 := by
    rw [Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos r),diff_nilpotent]
    rfl
  have h := diff_degree a f ht univ
  have e (s : Finset I) : (∑ i : I, if i ∈ s then a i else 0) = ∑ i ∈ s, a i := by
    rw [← sum_filter]
    congr 1
    ext
    simp
  simp_rw [e] at h
  exact h

#print axioms character_degree
end NewProof.Blocks
end
