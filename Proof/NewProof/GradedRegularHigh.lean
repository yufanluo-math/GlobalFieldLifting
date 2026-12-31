module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Distinct residues, an initial split torus element, and variation of its norm.
Adapted from the earlier proof project files
RegularFrobeniusResidueTuple.lean, RegularFrobeniusDVRDepth.lean, RegularFrobeniusNormVariation.lean. -/

section ResidueTuple
open scoped BigOperators

namespace NewProof.Graded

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

end NewProof.Graded
end ResidueTuple

section DVRDepth
open scoped BigOperators

namespace NewProof.Graded

private theorem product_first_coefficient {ι R : Type*} [CommRing R]
    (s : Finset ι) (d : R) (a : ι → R) :
    ∃ b : R, (∏ i ∈ s, (1 + d * a i)) = 1 + d * ((∑ i ∈ s, a i) + d * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b + a i * ((∑ j ∈ s, a j) + d * b), ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hb]
    ring

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The determinant-one diagonal construction from a trace-zero residue tuple.
The amount of each nonzero eigenvalue gap is the specified factor times a unit. -/
theorem exists_diagonal_units_with_gaps_and_depth {n : ℕ} {i₀ i₁ i₂ : Fin n}
    (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    (d q : R) (hd : IsLocalRing.residue R d = 0) (hq : IsUnit q)
    {c : Fin n → IsLocalRing.ResidueField R}
    (hc : (∑ i, c i) = 0) (hc₀₁ : c i₀ - c i₁ = 1) (hcInj : Function.Injective c) :
    ∃ t : Fin n → Rˣ, (∏ i, t i) = 1 ∧
      (t i₀ : R) = (1 + d * q) * (t i₁ : R) ∧
      (∀ i, IsLocalRing.residue R (t i : R) = 1) ∧
      (∀ i, d ∣ (t i : R) - 1) ∧
      (∀ i j, i ≠ j → ∃ u : Rˣ, (t i : R) - (t j : R) = (u : R) * d) := by
  classical
  let red := IsLocalRing.residue R
  have hq0 : red q ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit q).2 hq
  have hreduce (z : R) : red (1 + d * z) = 1 := by
    simp [red, hd]
  choose a ha using
    (fun i : Fin n => IsLocalRing.residue_surjective (R := R) (c i * red q))
  let b : Fin n → R := fun i =>
    if i = i₀ then q + a i₁ + d * q * a i₁
    else if i = i₂ then 0 else a i
  have hb₀ : b i₀ = q + a i₁ + d * q * a i₁ := by simp [b]
  have hb₁ : b i₁ = a i₁ := by simp [b, Ne.symm h₀₁, h₁₂]
  have hb₂ : b i₂ = 0 := by simp [b, Ne.symm h₀₂]
  have hbi (i : Fin n) (hi : i ≠ i₂) : red (b i) = c i * red q := by
    by_cases h : i = i₀
    · subst i
      have hci : c i₀ = 1 + c i₁ := by linear_combination hc₀₁
      rw [hb₀, hci]
      simp only [map_add, map_mul]
      rw [show red d = 0 from hd, zero_mul, zero_mul, add_zero, ha]
      ring
    · rw [show b i = a i by simp [b, h, hi], ha]
  let y (i : Fin n) : Rˣ :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit (1 + d * b i)).1
      (by rw [show IsLocalRing.residue R _ = 1 from hreduce _]; exact one_ne_zero)).unit
  have hy (i : Fin n) : (y i : R) = 1 + d * b i := IsUnit.unit_spec _
  have hy₂ : y i₂ = 1 := by
    apply Units.ext
    simp [hy, hb₂]
  let P : Rˣ := ∏ i, y i
  obtain ⟨r, hr⟩ := product_first_coefficient Finset.univ d b
  let z := (∑ i, b i) + d * r
  have hP : (P : R) = 1 + d * z := by
    change Units.coeHom R (∏ i, y i) = 1 + d * z
    rw [map_prod]
    simpa only [Units.coeHom_apply, hy, z] using hr
  have hredP : red (P : R) = 1 := hP ▸ hreduce _
  have hPinv : ((P⁻¹ : Rˣ) : R) * (P : R) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun u : Rˣ => (u : R)) (inv_mul_cancel P)
  have hredPinv : red ((P⁻¹ : Rˣ) : R) = 1 := by
    have hinv := congrArg red hPinv
    rwa [map_mul, hredP, mul_one, map_one] at hinv
  have hz : red z = -(c i₂ * red q) := by
    change red ((∑ i, b i) + d * r) = _
    rw [map_add, map_mul, show red d = 0 from hd, zero_mul, add_zero, map_sum]
    have hrest : ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i₂, red (b i) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).erase i₂, (c i * red q) := by
      apply Finset.sum_congr rfl
      exact fun i hi => hbi i (Finset.ne_of_mem_erase hi)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₂), hb₂, map_zero, add_zero, hrest]
    have sumcq : (∑ i, c i * red q) = 0 := by rw [← Finset.sum_mul, hc, zero_mul]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₂)] at sumcq
    linear_combination sumcq
  let t : Fin n → Rˣ := Function.update y i₂ P⁻¹
  let e : Fin n → R := Function.update b i₂ (-z * ((P⁻¹ : Rˣ) : R))
  have ht (i : Fin n) : (t i : R) = 1 + d * e i := by
    by_cases hi : i = i₂
    · subst i
      simp only [t, e, Function.update_self]
      have hinv : ((P⁻¹ : Rˣ) : R) * (1 + d * z) = 1 := by
        rw [← hP]
        exact hPinv
      linear_combination (norm := ring_nf) hinv
    · simpa only [t, e, Function.update_of_ne hi] using hy i
  have he (i : Fin n) : red (e i) = c i * red q := by
    by_cases hi : i = i₂
    · subst i
      simp only [e, Function.update_self, map_mul, map_neg, hz, neg_neg, hredPinv, mul_one]
    · simpa only [e, Function.update_of_ne hi] using hbi i hi
  refine ⟨t, ?_, ?_, fun i => congrArg red (ht i) |>.trans (hreduce _), ?_, ?_⟩
  · change (∏ i ∈ Finset.univ, Function.update y i₂ P⁻¹ i) = _
    rw [Finset.prod_update_of_mem (Finset.mem_univ i₂)]
    have hprod := Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (f := y) (Finset.mem_univ i₂)
    rw [hy₂, one_mul] at hprod
    rw [← hprod]
    exact inv_mul_cancel P
  · change ((Function.update y i₂ P⁻¹ i₀ : Rˣ) : R) =
      (1 + d * q) * ((Function.update y i₂ P⁻¹ i₁ : Rˣ) : R)
    simp only [Function.update_of_ne h₀₂, Function.update_of_ne h₁₂, hy, hb₀, hb₁]
    ring
  · intro i
    exact ⟨e i, by rw [ht]; ring⟩
  · intro i j hij
    have hred : red (e i - e j) ≠ 0 := by
      rw [map_sub, he, he, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (fun hh => hij (hcInj hh))) hq0
    let hu := (IsLocalRing.residue_ne_zero_iff_isUnit (e i - e j)).1 hred
    exact ⟨hu.unit, by rw [ht, ht, hu.unit_spec]; ring⟩

/-- Lemma 7.4's rank-at-least-three diagonal Frobenius over an actual DVR:
determinant one, commutator ratio Q, trivial residue, all gaps valuation s. -/
theorem exists_regular_diagonal_dvr_with_depth {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Fintype (IsLocalRing.ResidueField R)] {n : ℕ}
    (hn : 3 ≤ n) (hcard : n ^ 2 < Fintype.card (IsLocalRing.ResidueField R))
    {i₀ i₁ i₂ : Fin n} (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    {π : R} (hπ : Irreducible π) {s : ℕ} (hs : 0 < s) (q : Rˣ) :
    ∃ t : Fin n → Rˣ, (∏ i, t i) = 1 ∧
      (t i₀ : R) = (1 + π ^ s * (q : R)) * (t i₁ : R) ∧
      (∀ i, IsLocalRing.residue R (t i : R) = 1) ∧
      (∀ i, π ^ s ∣ (t i : R) - 1) ∧
      (∀ i j, i ≠ j → IsDiscreteValuationRing.addVal R ((t i : R) - (t j : R)) = s) := by
  have hresπ : IsLocalRing.residue R π = 0 := by
    by_contra hne
    exact hπ.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit π).1 hne)
  have hresπs : IsLocalRing.residue R (π ^ s) = 0 := by
    rw [map_pow, hresπ, zero_pow hs.ne']
  obtain ⟨c, hc, hc₀₁, hcInj⟩ := exists_traceZero_distinct_tuple hn hcard h₀₁
  obtain ⟨t, hprod, hratio, hres, hdepth, hgaps⟩ :=
    exists_diagonal_units_with_gaps_and_depth h₀₁ h₀₂ h₁₂ _ _ hresπs q.isUnit hc hc₀₁ hcInj
  refine ⟨t, hprod, hratio, hres, hdepth, fun i j hij => ?_⟩
  obtain ⟨u, hu⟩ := hgaps i j hij
  exact IsDiscreteValuationRing.addVal_def _ u hπ s hu

end NewProof.Graded
end DVRDepth

section NormVariation
open scoped BigOperators

namespace NewProof.Graded

/-- In rank at least three, one independent diagonal entry absorbs the determinant
when the norm changes. The entries of the resulting diagonal agree with the old
entries modulo every ideal containing the difference of the two norms. -/
theorem diagonal_norm_variation {ι R : Type*} [Fintype ι] [CommRing R]
    {i₀ i₁ i₂ : ι} (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂)
    (t : ι → Rˣ) (Q Q' : Rˣ) (hratio : t i₀ = Q * t i₁) :
    ∃ t' : ι → Rˣ, (∏ i, t' i) = (∏ i, t i) ∧ t' i₀ = Q' * t' i₁ ∧
      (∀ i, i ≠ i₀ → i ≠ i₂ → t' i = t i) ∧
      (∀ i, ∃ a : R, (t' i : R) - (t i : R) = ((Q' : R) - (Q : R)) * a) := by
  classical
  let v := Q' * Q⁻¹
  let f : ι → Rˣ := fun i => if i = i₀ then v else if i = i₂ then v⁻¹ else 1
  let t' : ι → Rˣ := fun i => f i * t i
  have hf₀ : f i₀ = v := by simp [f]
  have hf₁ : f i₁ = 1 := by simp [f, Ne.symm h₀₁, h₁₂]
  have hf₂ : f i₂ = v⁻¹ := by simp [f, Ne.symm h₀₂]
  have hprod : (∏ i, f i) = 1 := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hf₀]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h₀₂, Finset.mem_univ i₂⟩), hf₂]
    have hrest : (∏ i ∈ ((Finset.univ : Finset ι).erase i₀).erase i₂, f i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [f, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi), Finset.ne_of_mem_erase hi]
    simp [hrest]
  refine ⟨t', ?_, ?_, ?_, ?_⟩
  · simp [t', Finset.prod_mul_distrib, hprod]
  · simp [t', hf₀, hf₁, v, hratio, mul_assoc]
  · intro i hi₀ hi₂
    simp [t', f, hi₀, hi₂]
  · intro i
    by_cases hi₀ : i = i₀
    · subst i
      refine ⟨((Q⁻¹ : Rˣ) : R) * (t i₀ : R), ?_⟩
      have hunit : (Q : R) * ((Q⁻¹ : Rˣ) : R) = 1 := by
        simpa only [Units.val_mul, Units.val_one] using
          congrArg (fun w : Rˣ => (w : R)) (mul_inv_cancel Q)
      simp only [t', hf₀, v, Units.val_mul]
      linear_combination (norm := ring_nf) (t i₀ : R) * hunit
    · by_cases hi₂ : i = i₂
      · subst i
        refine ⟨-((Q'⁻¹ : Rˣ) : R) * (t i₂ : R), ?_⟩
        have hunit : (Q' : R) * ((Q'⁻¹ : Rˣ) : R) = 1 := by
          simpa only [Units.val_mul, Units.val_one] using
            congrArg (fun w : Rˣ => (w : R)) (mul_inv_cancel Q')
        have hinv : v⁻¹ = Q * Q'⁻¹ := by simp [v]
        simp only [t', hf₂, hinv, Units.val_mul]
        linear_combination (norm := ring_nf) (t i₂ : R) * hunit
      · exact ⟨0, by simp [t', f, hi₀, hi₂]⟩

end NewProof.Graded
end NormVariation
