module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A bound on multilinear degree on a Boolean cube, expressed without
choosing coordinates. A sum of functions on at most d bits has degree
at most d. The number of summands is unrestricted. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}


def Depends (s : Finset I) (f : Finset I → V) : Prop :=
  ∀ x y : Finset I, (∀ i ∈ s, (i ∈ x ↔ i ∈ y)) → f x = f y

inductive Low [AddCommMonoid V] (d : ℕ) : (Finset I → V) → Prop
  | piece (s : Finset I) (f : Finset I → V) (size : s.card ≤ d) (dep : Depends s f) : Low d f
  | add {f g : Finset I → V} (hf : Low d f) (hg : Low d g) : Low d (fun x => f x + g x)

namespace Low
section Additive
variable [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid Z]
  {f g : Finset I → V} {k : Finset I → W}

theorem mono (hf : Low a f) (hab : a ≤ b) : Low b f := by
  induction hf with
  | piece s f n h => exact .piece _ _ (n.trans hab) h
  | add _ _ h k => exact .add h k

theorem const (v : V) : Low d (fun _ : Finset I => v) :=
  .piece ∅ _ (by simp) (fun _ _ _ => rfl)

theorem map (hf : Low a f) (L : V → W) (add : ∀ x y, L (x+y) = L x + L y) :
    Low a (fun x => L (f x)) := by
  induction hf with
  | piece s f n h => exact .piece s _ n (fun x y e => congrArg L (h x y e))
  | add _ _ h k => simp only [add]; exact h.add k

theorem bi (hf : Low a f) (hk : Low b k) (B : V → W → Z)
    (left : ∀ x y z, B (x+y) z = B x z + B y z)
    (right : ∀ x y z, B x (y+z) = B x y + B x z) :
    Low (a+b) (fun t => B (f t) (k t)) := by
  classical
  induction hf with
  | add _ _ h h' => simp only [left]; exact h.add h'
  | piece s f n h =>
    induction hk with
    | add _ _ k k' => simp only [right]; exact k.add k'
    | piece t k m e =>
      apply Low.piece (s ∪ t) _ ((card_union_le _ _).trans (Nat.add_le_add n m))
      exact fun x y r => congrArg₂ B (h x y fun i hi => r i (mem_union_left _ hi))
        (e x y fun i hi => r i (mem_union_right _ hi))

theorem sum (s : Finset J) (F : J → Finset I → V) (h : ∀ j ∈ s, Low d (F j)) :
    Low d (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

end Additive

theorem neg [AddCommGroup V] {f : Finset I → V} (hf : Low d f) : Low d (fun x => -f x) :=
  hf.map (fun x => -x) neg_add

theorem sub [AddCommGroup V] {f g : Finset I → V} (hf : Low d f) (hg : Low d g) :
    Low d (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

section Ring
variable [Semiring V] {f g : Finset I → V}

theorem mul (hf : Low a f) (hg : Low b g) : Low (a+b) (fun x => f x * g x) :=
  hf.bi hg (· * ·) add_mul mul_add

theorem pow (hf : Low a f) (n : ℕ) : Low (a*n) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ,Nat.mul_succ]; exact ih.mul hf

theorem prod [CommSemiring W] (s : Finset J) (F : J → Finset I → W)
    (h : ∀ j ∈ s, Low d (F j)) : Low (d*s.card) (fun x => ∏ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert j s hj ih =>
    simp only [prod_insert hj,card_insert_of_notMem hj,Nat.mul_succ,add_comm (d*s.card)]
    exact (h j (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

end Ring
end Low
#print axioms Low.bi
#print axioms Low.prod
end NewProof.Blocks
end
