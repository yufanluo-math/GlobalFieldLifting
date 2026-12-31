module

public import GlobalProof.CompactGalois

@[expose] public section


/-!
# Detecting integrality by reduction

For an algebraic element x we construct a single element t which reduces
to 1 at every prolongation containing x, and to 0 at every other
prolongation. Normalize the polynomial relation at the last coefficient
of greatest value, and sum the terms at and above that index.
-/

noncomputable section
namespace GlobalProof.FF.Prolong
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {w : ValuationSubring L} {a b : L}

theorem small_mul (ha : a ∈ w.nonunits) (hb : b ∈ w) : a * b ∈ w.nonunits := by
  rw [w.mem_nonunits_iff, map_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left zero_le
    (w.mem_nonunits_iff.mp ha) ((w.valuation_le_one_iff b).mpr hb)

theorem small_pow (ha : a ∈ w.nonunits) {m : ℕ} (hm : 0 < m) : a ^ m ∈ w.nonunits := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ']
  exact small_mul ha (pow_mem (ValuationSubring.nonunits_subset ha) r)

omit [Algebra K L] in
theorem small_comap (f : K →+* L) (x : K) :
    x ∈ (w.comap f).nonunits ↔ f x ∈ w.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    map_eq_zero_iff f f.injective, ← map_inv₀, ValuationSubring.mem_comap]

private theorem peak (v : ValuationSubring K) (P : K[X]) (hP : P ≠ 0) :
    ∃ k ∈ P.support, (∀ j ∈ P.support, P.coeff j / P.coeff k ∈ v) ∧
      ∀ j ∈ P.support, k < j → P.coeff j / P.coeff k ∈ v.nonunits := by
  let d := fun j => v.valuation (P.coeff j)
  obtain ⟨r,hr,hmax⟩ := P.support.exists_max_image d (support_nonempty.mpr hP)
  let s := P.support.filter (fun j => d j = d r)
  obtain ⟨k,hk,hdeg⟩ := s.exists_max_image id ⟨r, Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hk
  have pos : 0 < v.valuation (P.coeff k) :=
    v.valuation.pos_iff.mpr (mem_support_iff.mp h₁)
  refine ⟨k,h₁,?_,?_⟩
  · intro j hj
    rw [← v.valuation_le_one_iff,map_div₀,div_le_one₀ pos]
    exact (hmax j hj).trans_eq h₂.symm
  · intro j hj hjk
    rw [v.mem_nonunits_iff,map_div₀,div_lt_one₀ pos]
    refine lt_of_le_of_ne ((hmax j hj).trans_eq h₂.symm) ?_
    intro h
    exact hjk.not_ge (hdeg j (Finset.mem_filter.mpr ⟨hj,h.trans h₂⟩))

theorem test (v : ValuationSubring K) (x : L) (hx : IsIntegral K x) :
    ∃ t : L, ∀ w : ValuationSubring L, w.comap (algebraMap K L) = v →
      (x ∈ w → t - 1 ∈ w.nonunits) ∧ (x ∉ w → t ∈ w.nonunits) := by
  by_cases hz : x = 0
  · subst x
    exact ⟨1, fun w _ => ⟨fun _ => by simp, fun h => (h (zero_mem w)).elim⟩⟩
  let P := minpoly K x
  let i := algebraMap K L
  obtain ⟨k,hk,hlo,hhi⟩ := peak v P (minpoly.ne_zero hx)
  let c (j : ℕ) := i (P.coeff j / P.coeff k) * (x^j / x^k)
  have ck : c k = 1 := by
    unfold c
    rw [div_self (mem_support_iff.mp hk),map_one,div_self (pow_ne_zero _ hz),one_mul]
  have total : ∑ j ∈ P.support, c j = 0 := by
    have hp : ∑ j ∈ P.support, i (P.coeff j) * x^j = 0 := by
      simpa only [aeval_def,eval₂_eq_sum,sum_def] using minpoly.aeval K x
    calc
      _ = ∑ j ∈ P.support, (i (P.coeff j) * x^j) * (i (P.coeff k) * x^k)⁻¹ := by
        apply Finset.sum_congr rfl
        intro j _
        unfold c
        rw [map_div₀,div_mul_div_comm,div_eq_mul_inv]
      _ = 0 := by rw [← Finset.sum_mul,hp,zero_mul]
  let u := P.support.filter (fun j => k ≤ j)
  let d := P.support.filter (fun j => ¬ k ≤ j)
  refine ⟨∑ j ∈ u, c j, fun w hw => ⟨?_,?_⟩⟩
  · intro h
    have e : ∑ j ∈ u.erase k, c j = (∑ j ∈ u, c j) - 1 := by
      apply eq_sub_iff_add_eq.mpr
      rw [← ck]
      exact Finset.sum_erase_add _ _ (Finset.mem_filter.mpr ⟨hk, le_rfl⟩)
    rw [← e]
    apply sum_mem
    intro j hj
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hj
    obtain ⟨hs,hle⟩ := Finset.mem_filter.mp hs
    have sm : i (P.coeff j / P.coeff k) ∈ w.nonunits := by
      rw [← small_comap,show w.comap i = v from hw]
      exact hhi j hs (lt_of_le_of_ne hle (Ne.symm hne))
    apply small_mul sm
    rw [div_eq_mul_inv, ← pow_sub₀ _ hz hle]
    exact pow_mem h _
  · intro h
    have e : (∑ j ∈ u, c j) = -(∑ j ∈ d, c j) :=
      eq_neg_of_add_eq_zero_left ((Finset.sum_filter_add_sum_filter_not P.support
        (fun j => k ≤ j) c).trans total)
    rw [e]
    apply neg_mem
    apply sum_mem
    intro j hj
    obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hj
    have hi : i (P.coeff j / P.coeff k) ∈ w := by
      rw [← ValuationSubring.mem_comap,show w.comap i = v from hw]
      exact hlo j hs
    have e' : x^j / x^k = (x⁻¹)^(k-j) := by
      rw [inv_pow,pow_sub₀ _ hz (lt_of_not_ge hlt).le,mul_inv_rev,inv_inv,div_eq_mul_inv]
    unfold c
    rw [e',mul_comm]
    exact small_mul (small_pow (w.inv_mem_nonunits_iff.mpr (.inr h))
      (Nat.sub_pos_of_lt (lt_of_not_ge hlt))) hi

#print axioms test

end GlobalProof.FF.Prolong
end
