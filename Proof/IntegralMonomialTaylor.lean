module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open NNReal Filter

set_option maxHeartbeats 1500000

theorem norm_sum_le_bound_of_ultrametric {R α : Type*} [NormedAddCommGroup R] [IsUltrametricDist R]
    (s : Finset α) (f : α → R) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (IsUltrametricDist.isNonarchimedean_norm _ _).trans
    exact max_le (hf i (Finset.mem_insert_self ..))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem norm_hasSum_le_bound_of_ultrametric {R α : Type*} [NormedAddCommGroup R]
    [IsUltrametricDist R] (f : α → R) (v : R) (hs : HasSum f v) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) : ‖v‖ ≤ C := by
  have hclosed : IsClosed {z : R | ‖z‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hclosed.mem_of_tendsto hs (Filter.Eventually.of_forall fun s =>
    norm_sum_le_bound_of_ultrametric s f C hC (fun i _ => hf i))

private theorem norm_list_prod_map_le {R α : Type*} [NormedCommRing R] [NormOneClass R]
    (xs : List α) (x : α → R) (r : ℝ) (hr : 0 ≤ r) (hx : ∀ i, ‖x i‖ ≤ r) :
    ‖(xs.map x).prod‖ ≤ r ^ xs.length := by
  induction xs with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (hx i) ih (norm_nonneg _) hr).trans_eq (mul_comm _ _))

private theorem norm_list_prod_map_sub_le {R α : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] (xs : List α) (x y : α → R) (r D : ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hx : ∀ i, ‖x i‖ ≤ r) (hy : ∀ i, ‖y i‖ ≤ r)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖(xs.map x).prod - (xs.map y).prod‖ ≤ r ^ (xs.length - 1) * D := by
  induction xs with
  | nil => simpa using hD
  | cons i s ih =>
    by_cases hs : s = []
    · subst s
      simpa using hxy i
    have hs' : 0 < s.length := List.length_pos_iff.mpr hs
    have hl : s.length = s.length - 1 + 1 := by omega
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    have he : x i * (s.map x).prod - y i * (s.map y).prod =
        (x i - y i) * (s.map x).prod + y i * ((s.map x).prod - (s.map y).prod) := by ring
    rw [he]
    apply (IsUltrametricDist.isNonarchimedean_norm _ _).trans
    apply max_le
    · exact (norm_mul_le _ _).trans
        ((mul_le_mul (hxy i) (norm_list_prod_map_le s x r hr hx) (norm_nonneg _) hD).trans_eq
          (mul_comm _ _))
    · refine (norm_mul_le _ _).trans ((mul_le_mul (hy i) ih (norm_nonneg _) hr).trans_eq ?_)
      calc
        r * (r ^ (s.length - 1) * D) = (r ^ (s.length - 1) * r) * D := by ring
        _ = r ^ s.length * D := by rw [← pow_succ, ← hl]

private theorem prod_map_toMultiset {R α : Type*} [CommMonoid R]
    (d : α →₀ ℕ) (x : α → R) :
    (d.toMultiset.map x).prod = d.prod fun i n => x i ^ n := by
  refine d.induction ?_ ?_
  · simp
  · intro i n s hi hn ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton,
      Multiset.prod_singleton]
    rw [Finsupp.prod_add_index' (fun i => pow_zero (x i)) (fun i => pow_add (x i)),
      Finsupp.prod_single_index]
    exact pow_zero _

/-- Ultrametric monomial differences on a closed polydisc gain all but
one of the powers of the radius. -/
theorem norm_monomial_sub_le_of_ultrametric {R α : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] (d : α →₀ ℕ) (x y : α → R) (r D : ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D) (hx : ∀ i, ‖x i‖ ≤ r) (hy : ∀ i, ‖y i‖ ≤ r)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖(d.prod fun i n => x i ^ n) - d.prod (fun i n => y i ^ n)‖ ≤ r ^ (d.degree - 1) * D := by
  obtain ⟨xs, hxs⟩ := Quotient.exists_rep d.toMultiset
  have hxs' : (xs : Multiset α) = d.toMultiset := hxs
  have hcard : xs.length = d.degree := by
    rw [← Multiset.coe_card, hxs', Finsupp.card_toMultiset]
    rfl
  have hprod (z : α → R) : (xs.map z).prod = d.prod fun i n => z i ^ n := by
    have h : ((xs : Multiset α).map z).prod = d.prod fun i n => z i ^ n := by
      rw [hxs', prod_map_toMultiset]
    exact h
  simpa only [hprod, hcard] using norm_list_prod_map_sub_le xs x y r D hr hD hx hy hxy

#print axioms norm_hasSum_le_bound_of_ultrametric
#print axioms norm_monomial_sub_le_of_ultrametric

end LiftingCharZero.PadicFixedDeterminant
