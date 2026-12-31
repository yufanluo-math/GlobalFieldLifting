module

public import RegularFrobeniusResidueTuple
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


open scoped BigOperators

namespace RegularFrobenius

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

#print axioms exists_regular_diagonal_dvr_with_depth

end RegularFrobenius
