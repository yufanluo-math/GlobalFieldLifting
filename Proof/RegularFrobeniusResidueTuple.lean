module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic

@[expose] public section


open scoped BigOperators

namespace RegularFrobenius

private theorem exists_other {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ l : Fin n, l ≠ i ∧ l ≠ j := by
  by_contra! h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
    intro l _
    by_cases he : l = i
    · simp [he]
    · simp [h l he]
  have hcard := Finset.card_le_card hsub
  simp [hij] at hcard
  omega

private def basisVector {n : ℕ} {k : Type*} [Zero k] [One k] (i j : Fin n) : k :=
  if j = i then 1 else 0

private theorem sum_basisVector {n : ℕ} {k : Type*} [Semiring k] (i : Fin n) :
    (∑ j, (basisVector i j : k)) = 1 := by
  simp [basisVector]

variable {n : ℕ} {k : Type*} [Field k] [Fintype k]

private def AffineTuple (i₀ i₁ : Fin n) :=
  {x : Fin n → k // (∑ i, x i) = 0 ∧ x i₀ - x i₁ = 1}

private def DistinctPair (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

private def Collision (i₀ i₁ : Fin n) (ij : DistinctPair n) :=
  {x : AffineTuple (k := k) i₀ i₁ // x.1 ij.1.1 = x.1 ij.1.2}

/-- A trace-zero diagonal with prescribed first-to-second difference and no repeated
entries exists over a finite field of order greater than the square of the rank. -/
theorem exists_traceZero_distinct_tuple (hn : 3 ≤ n) (hq : n ^ 2 < Fintype.card k)
    {i₀ i₁ : Fin n} (h₀₁ : i₀ ≠ i₁) :
    ∃ x : Fin n → k, (∑ i, x i) = 0 ∧ x i₀ - x i₁ = 1 ∧ Function.Injective x := by
  classical
  let S := AffineTuple (k := k) i₀ i₁
  let J := DistinctPair n
  let C := Collision (k := k) i₀ i₁
  let : Fintype S := by unfold S AffineTuple; infer_instance
  let : Fintype J := by unfold J DistinctPair; infer_instance
  let (ij : J) : Fintype (C ij) := by unfold C Collision; infer_instance
  obtain ⟨l, hl₀, hl₁⟩ := exists_other hn h₀₁
  let base : Fin n → k := fun t => basisVector i₀ t - basisVector l t
  have hbase : base ∈ ({x : Fin n → k | (∑ i, x i) = 0 ∧ x i₀ - x i₁ = 1} : Set _) := by
    constructor
    · simp [base, Finset.sum_sub_distrib, sum_basisVector]
    · simp [base, basisVector, Ne.symm h₀₁, Ne.symm hl₀, Ne.symm hl₁]
  have hS : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨base, hbase⟩⟩
  by_contra! hno
  have hcovered : Function.Surjective (fun d : Sigma C => d.2.1) := by
    intro x
    have h := hno x.1 x.2.1 x.2.2
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hne⟩ := h
    exact ⟨⟨⟨(i, j), hne⟩, ⟨x, he⟩⟩, rfl⟩
  have hpath (ij : J) :
      ∃ w : Fin n → k, Nonempty (C ij) →
        (∑ t, w t) = 0 ∧ w i₀ - w i₁ = 0 ∧ w ij.1.1 - w ij.1.2 = 1 := by
    by_cases h : Nonempty (C ij)
    · let x : C ij := Classical.choice h
      obtain ⟨l, hli, hlj⟩ := exists_other hn ij.2
      let v : Fin n → k := fun t => basisVector ij.1.1 t - basisVector l t
      let a : k := v i₀ - v i₁
      have hvs : (∑ t, v t) = 0 := by simp [v, Finset.sum_sub_distrib, sum_basisVector]
      have hvd : v ij.1.1 - v ij.1.2 = 1 := by
        simp [v, basisVector, Ne.symm ij.2, Ne.symm hli, Ne.symm hlj]
      refine ⟨fun t => v t - a * x.1.1 t, fun _ => ⟨?_, ?_, ?_⟩⟩
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hvs, x.1.2.1, mul_zero, sub_zero]
      · calc
          v i₀ - a * x.1.1 i₀ - (v i₁ - a * x.1.1 i₁) =
              a - a * (x.1.1 i₀ - x.1.1 i₁) := by dsimp [a]; ring
          _ = 0 := by rw [x.1.2.2, mul_one, sub_self]
      · change v ij.1.1 - a * x.1.1 ij.1.1 - (v ij.1.2 - a * x.1.1 ij.1.2) = 1
        rw [x.2]
        calc
          _ = v ij.1.1 - v ij.1.2 := by ring
          _ = 1 := hvd
    · exact ⟨0, fun h' => (h h').elim⟩
  choose w hw using hpath
  let shifted (d : Sigma C) (a : k) : S :=
    ⟨fun t => d.2.1.1 t + a * w d.1 t, by
      have hc := hw d.1 ⟨d.2⟩
      constructor
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, d.2.1.2.1, hc.1, mul_zero, add_zero]
      · calc
          d.2.1.1 i₀ + a * w d.1 i₀ - (d.2.1.1 i₁ + a * w d.1 i₁) =
              (d.2.1.1 i₀ - d.2.1.1 i₁) + a * (w d.1 i₀ - w d.1 i₁) := by ring
          _ = 1 := by rw [d.2.1.2.2, hc.2.1, mul_zero, add_zero]⟩
  have hshifted (d : Sigma C) (a : k) :
      (shifted d a).1 d.1.1.1 - (shifted d a).1 d.1.1.2 = a := by
    have hc := hw d.1 ⟨d.2⟩
    change d.2.1.1 d.1.1.1 + a * w d.1 d.1.1.1 -
      (d.2.1.1 d.1.1.2 + a * w d.1 d.1.1.2) = a
    calc
      _ = (d.2.1.1 d.1.1.1 - d.2.1.1 d.1.1.2) +
        a * (w d.1 d.1.1.1 - w d.1 d.1.1.2) := by ring
      _ = a := by rw [d.2.2, sub_self, hc.2.2, mul_one, zero_add]
  let f : Sigma C × k → J × S := fun (d, a) => (d.1, shifted d a)
  have hf : Function.Injective f := by
    rintro ⟨⟨i, x⟩, a⟩ ⟨⟨j, y⟩, b⟩ hab
    have hi : i = j := congrArg Prod.fst hab
    subst j
    have hxy : shifted ⟨i, x⟩ a = shifted ⟨i, y⟩ b := congrArg Prod.snd hab
    have hat : a = b := by
      rw [← hshifted ⟨i, x⟩ a, ← hshifted ⟨i, y⟩ b, hxy]
    subst b
    have hxy' : x = y := by
      apply Subtype.ext
      apply Subtype.ext
      funext t
      have ht := congrArg (fun z : S => z.1 t) hxy
      exact add_right_cancel ht
    subst y
    rfl
  have hDS := Fintype.card_le_of_surjective _ hcovered
  have hDJ := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod] at hDJ
  have hJ : Fintype.card J ≤ n ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun ij : J => (ij.1 : Fin n × Fin n)) Subtype.val_injective
    simpa [Fintype.card_prod, pow_two] using h
  have hfinal : Fintype.card S * Fintype.card k ≤ Fintype.card S * n ^ 2 := calc
    _ ≤ Fintype.card (Sigma C) * Fintype.card k := Nat.mul_le_mul_right _ hDS
    _ ≤ Fintype.card J * Fintype.card S := hDJ
    _ ≤ n ^ 2 * Fintype.card S := Nat.mul_le_mul_right _ hJ
    _ = _ := Nat.mul_comm _ _
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hq hS)) hfinal

#print axioms exists_traceZero_distinct_tuple

end RegularFrobenius
