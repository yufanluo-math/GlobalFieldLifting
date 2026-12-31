module

public import NewProof.BlocksCoordinates
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Nontrivial common zeros on a sufficiently large Boolean cube. An
alternating sum detects the coefficient of the full squarefree monomial. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}

variable [CommRing V] {p : ℕ} [Fact p.Prime]

def topCoeff (s : Finset I) (f : Finset I → V) : V :=
  ∑ t ∈ s.powerset, (-1 : V)^t.card * f t

theorem Depends.top_zero {s t : Finset I} {f : Finset I → V}
    (dep : Depends s f) (lt : s.card < t.card) : topCoeff t f = 0 := by
  classical
  obtain ⟨i,hi,hs⟩ := exists_mem_notMem_of_card_lt_card lt
  let w := t.erase i
  have hw : i ∉ w := notMem_erase _ _
  have hsub (x : Finset I) (hx : x ∈ w.powerset) : i ∉ x :=
    fun e => hw (mem_powerset.mp hx e)
  have disj : Disjoint w.powerset (w.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro u hu he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact hsub _ hu (mem_insert_self _ _)
  have inj : Set.InjOn (insert i : Finset I → Finset I) (↑w.powerset : Set (Finset I)) := by
    intro x hx y hy e
    have eq := congrArg (fun s : Finset I => s.erase i) e
    simpa [erase_insert (hsub x hx),erase_insert (hsub y hy)] using eq
  have he (u : Finset I) : f (insert i u) = f u := by
    apply dep
    intro j hj
    have h : j ≠ i := fun e => hs (e ▸ hj)
    simp [h]
  have split : t = insert i w := (insert_erase hi).symm
  unfold topCoeff
  rw [split,powerset_insert,sum_union disj,sum_image inj,← sum_add_distrib]
  apply sum_eq_zero
  intro x hx
  rw [card_insert_of_notMem (hsub _ hx),pow_succ,he,mul_neg_one,neg_mul,add_neg_cancel]

theorem Low.top_zero {s : Finset I} {f : Finset I → V} (h : Low d f) (lt : d < s.card) :
    topCoeff s f = 0 := by
  induction h with
  | piece u f n dep => exact dep.top_zero (n.trans_lt lt)
  | add _ _ ha hb =>
    unfold topCoeff at *
    simp only [mul_add,sum_add_distrib,ha,hb,add_zero]

theorem nonzero_block [Fintype I] [Fintype J] (F : J → Finset I → ZMod p)
    (degree : ∀ j, Low d (F j)) (zero : ∀ j, F j ∅ = 0)
    (size : d*(p-1)*Fintype.card J < Fintype.card I) :
    ∃ t : Finset I, t.Nonempty ∧ ∀ j, F j t = 0 := by
  classical
  by_contra! fail
  let P := fun t => ∏ j : J, (1 - (F j t)^(p-1))
  have low : Low (d*(p-1)*Fintype.card J) P := by
    simpa only [card_univ] using Low.prod univ (fun j t => 1 - F j t ^ (p-1))
      (fun j _ => (Low.const _).sub ((degree j).pow (p-1)))
  have hp := (Fact.out : p.Prime).two_le
  have he : P ∅ = 1 := by simp [P,zero,zero_pow (show p-1 ≠ 0 by omega)]
  have van (t) (ne : t ≠ ∅) : P t = 0 := by
    obtain ⟨j,hj⟩ := fail t (nonempty_iff_ne_empty.mpr ne)
    exact prod_eq_zero (mem_univ j) (by rw [ZMod.pow_card_sub_one_eq_one hj,sub_self])
  have e := low.top_zero (s := univ) (by simpa using size)
  unfold topCoeff at e
  rw [sum_eq_single ∅] at e
  · simp [he] at e
  · intro u _ h
    rw [van _ h,mul_zero]
  · simp

#print axioms nonzero_block
end NewProof.Blocks
end
