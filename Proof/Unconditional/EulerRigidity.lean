module

public import Unconditional.EulerSections

@[expose] public section


noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {A B C : Divisor k K} {p : ℕ} {x dx u du : K}

theorem variation_at (hp : 0 < p) (hp' : (p : K) ≠ 0) (ha : 0 ≤ A)
    (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (v : Place k K)
    (hu : v.valuation u = WithZero.exp (B v-A v)) (hb : du ∈ L B)
    (hz : ((p : K) * u^(p-1) * du - dx * (u^p / x)) / x ∈ L (p • (B-C))) :
    v.valuation (dx / x) ≤ WithZero.exp (A v) := by
  have h0 : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (A v) := by
    rw [← WithZero.exp_zero,WithZero.exp_le_exp]
    exact Finsupp.le_def.mp ha v
  have h1 := variation_integral hp hx hd v hu dx du hz
  have h2 : v.valuation ((p : K) * du / u) ≤ WithZero.exp (A v) := by
    rw [map_div₀,map_mul,scalar_unit hp',one_mul,hu]
    calc
      _ ≤ WithZero.exp (B v) / WithZero.exp (B v-A v) :=
        div_le_div_of_nonneg_right (hb v) zero_le
      _ = _ := by rw [← WithZero.exp_sub,sub_sub_cancel]
  simpa using Valuation.map_sub_le v.valuation h2 (h1.trans h0)

theorem variation_at_zero (hp : 0 < p) (hp' : (p : K) ≠ 0)
    (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (v : Place k K)
    (hu : v.valuation u = WithZero.exp (B v-A v))
    (hz : ((p : K) * u^(p-1) * du - 0 * (u^p / x)) / x ∈ L (p • (B-C))) :
    v.valuation du ≤ WithZero.exp (B v-A v) := by
  have h := variation_integral hp hx hd v hu 0 du hz
  rw [zero_div,sub_zero,map_div₀,map_mul,scalar_unit hp',one_mul,hu] at h
  exact (div_le_one₀ (show 0 < WithZero.exp (B v-A v) from
    lt_of_le_of_ne zero_le (Ne.symm WithZero.exp_ne_zero))).mp h

theorem test_in_space {y : I → K} (hy : Submodule.span k (Set.range y) = L (B-A))
    (a : Tests I) : test a y ∈ L (B-A) := by
  have hm (i : I) : y i ∈ L (B-A) := hy ▸ Submodule.subset_span (Set.mem_range_self i)
  cases a with
  | inl i => exact hm i
  | inr ij => exact (L (B-A)).add_mem (hm ij.1) (hm ij.2)

theorem rigid {x : L (p • C)} {T : Submodule k K}
    (hp : 0 < p) (hp' : (p : K) ≠ 0) (ha : 0 ≤ A) (hr : finrank k (L A) = 1)
    (hx : x.val ≠ 0) (hd : divisor x.val = p • (A-C))
    (φ : L (p • C) →ₗ[k] k) (hs : φ x = 1)
    (ht : T ≤ L B) (htd : Disjoint (L (B-A)) T)
    {y : I → K} (hy : Submodule.span k (Set.range y) = L (B-A))
    (hg : ∀ v, A v ≠ 0 → L (B-A) ≠ L (B-A-pointDivisor v)) :
    tangent x.val y p φ T (L (p • (B-C))) := by
  intro dx dy hdφ hz
  have hdx : dx.val / x.val ∈ L A := by
    intro v
    by_cases hv : A v = 0
    · rw [map_div₀,val_divisor hx hd,hv,sub_zero,WithZero.exp_zero]
      apply div_le_one_of_le₀ _ zero_le
      simpa only [Finsupp.smul_apply] using dx.property v
    obtain ⟨i,hi⟩ := generating_basis y hy (hg v hv)
    exact variation_at hp hp' ha hx hd v hi (ht (dy i).property) (hz (.inl i))
  obtain ⟨a,he⟩ := constant_of_rank_one ha hr hdx
  have hx' : dx = a • x := by
    apply Subtype.ext
    rw [Submodule.coe_smul,Algebra.smul_def]
    exact (div_eq_iff hx).mp he
  rw [hx',map_smul,hs,smul_eq_mul,mul_one] at hdφ
  have hd0 : dx = 0 := by rw [hx',hdφ,zero_smul]
  rw [hd0] at hz
  refine ⟨hd0,?_⟩
  funext i
  apply Subtype.ext
  apply Submodule.disjoint_def.mp htd _ _ (dy i).property
  intro v
  by_cases hv : A v = 0
  · rw [Finsupp.sub_apply,hv,sub_zero]
    exact ht (dy i).property v
  obtain ⟨j,hj⟩ := generating_basis y hy (hg v hv)
  have hgen (a : Tests I) (h : v.valuation (test a y) = WithZero.exp (B v - A v)) :
      v.valuation (testMap T a dy) ≤ WithZero.exp (B v - A v) :=
    variation_at_zero hp hp' hx hd v h (hz a)
  rw [Finsupp.sub_apply]
  have hi : v.valuation (y i) ≤ WithZero.exp (B v - A v) := by
    simpa [test] using test_in_space hy (.inl i) v
  rcases hi.eq_or_lt with hi | hi
  · exact hgen (.inl i) hi
  have hij : v.valuation (y i + y j) = WithZero.exp (B v - A v) := by
    rw [Valuation.map_add_eq_of_lt_right v.valuation (hi.trans_eq hj.symm),hj]
  have hsum : v.valuation ((dy i).val + (dy j).val) ≤ WithZero.exp (B v-A v) :=
    hgen (.inr (i,j)) hij
  have hsub : v.valuation (dy j).val ≤ WithZero.exp (B v-A v) := hgen (.inl j) hj
  simpa using Valuation.map_sub_le v.valuation hsum hsub

#print axioms rigid
end GlobalProof.FF.EulerGrowth
end
