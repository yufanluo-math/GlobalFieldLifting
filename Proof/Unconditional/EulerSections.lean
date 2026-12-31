module

public import Unconditional.EulerRep
public import Unconditional.EulerEquations

@[expose] public section


/-!
# Rigidity for a reduced effective representative

Write div(x) = p(A−C), where L(A) consists of constants. At a prime
where u generates L(B−A), the two sections u^p / x and its first-order
variation belong to L(p(B−C)), and the first generates there. Hence
p du/u − dx/x is integral there. First this puts dx/x in L(A); then the
normalization forces dx = 0. Applying the same argument to generators
and their pairwise sums gives du ∈ L(B−A) for all the generators.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {A B C : Divisor k K} {p : ℕ} {x u : K}

theorem val_divisor {x : K} (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (v : Place k K) :
    v.valuation x = WithZero.exp (p • (C v - A v)) := by
  have hv := DFunLike.congr_fun hd v
  rw [divisor_apply,Finsupp.smul_apply,Finsupp.sub_apply] at hv
  rw [v.valuation_eq_exp_neg_ord hx,hv]
  congr 1
  rw [← smul_neg,neg_sub]

theorem x_section (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (ha : 0 ≤ A) :
    x ∈ L (p • C) := by
  rw [mem_L_iff_le hx,hd,smul_sub,sub_add_cancel]
  exact nsmul_nonneg ha _

theorem z_section (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (hu : u ∈ L (B-A)) :
    u ^ p / x ∈ L (p • (B-C)) := by
  intro v
  rw [map_div₀,map_pow,val_divisor hx hd]
  have he : v.valuation u ≤ WithZero.exp (B v - A v) := by
    simpa only [Finsupp.sub_apply] using hu v
  calc
    _ ≤ WithZero.exp (B v-A v)^p / WithZero.exp (p • (C v-A v)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left' he _) zero_le
    _ = _ := by
      rw [← WithZero.exp_nsmul,← WithZero.exp_sub,Finsupp.smul_apply,Finsupp.sub_apply]
      congr 1
      rw [← smul_sub,sub_sub_sub_cancel_right]

theorem powers_section (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : u ∈ L (B-A)) (n : Fin p) :
    u ^ n.val ∈ L (p • B) := by
  intro v
  have h : v.valuation u ≤ WithZero.exp (B v) := L_mono (sub_le_self B ha) hu v
  rw [map_pow,Finsupp.smul_apply,WithZero.exp_nsmul]
  have h0 : 0 ≤ B v := Finsupp.le_def.mp hb v
  have h1 : 1 ≤ WithZero.exp (B v) := by rw [← WithZero.exp_zero,WithZero.exp_le_exp]; exact h0
  exact (pow_le_pow_left' h _).trans (pow_le_pow_right' h1 (le_of_lt n.isLt))

theorem generating_basis (y : I → K) (hy : Submodule.span k (Set.range y) = L (B-A))
    {v : Place k K} (hv : L (B-A) ≠ L (B-A-pointDivisor v)) :
    ∃ i : I, v.valuation (y i) = WithZero.exp (B v - A v) := by
  classical
  by_contra! h
  apply hv
  refine le_antisymm ?_ (L_mono (sub_le_self _ (point_pos v)))
  rw [← hy,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hm : y i ∈ L (B-A) := hy ▸ Submodule.subset_span (Set.mem_range_self i)
  by_cases h0 : y i = 0
  · rw [h0]; exact Submodule.zero_mem _
  have he : v.ord (y i) + (B v-A v) ≠ 0 := by
    intro e
    apply h i
    rw [v.valuation_eq_exp_neg_ord h0,show -v.ord (y i) = _ from (by omega : -v.ord (y i) = B v-A v)]
  change y i ∈ L (B-A-pointDivisor v)
  rw [mem_L_iff_le h0,Finsupp.le_def]
  intro w
  have hw := Finsupp.le_def.mp ((mem_L_iff_le h0).mp hm) w
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply,divisor_apply,
    pointDivisor,Finsupp.single_apply] at hw ⊢
  split_ifs with h
  · subst w; omega
  · omega

theorem scalar_unit (hp : (p : K) ≠ 0) (v : Place k K) : v.valuation (p : K) = 1 := by
  have hk : (p : k) ≠ 0 := by
    intro h
    apply hp
    rw [← map_natCast (algebraMap k K),h,map_zero]
  simpa using v.valuation_algebraMap' hk

theorem variation_integral (hp : 0 < p)
    (hx : x ≠ 0) (hd : divisor x = p • (A-C)) (v : Place k K)
    (hu : v.valuation u = WithZero.exp (B v-A v)) (dx du : K)
    (hz : ((p : K) * u^(p-1) * du - dx * (u^p / x)) / x ∈ L (p • (B-C))) :
    v.valuation ((p : K) * du / u - dx / x) ≤ 1 := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact WithZero.exp_ne_zero hu.symm
  have he : v.valuation (u^p / x) = WithZero.exp ((p • (B-C)) v) := by
    rw [map_div₀,map_pow,hu,val_divisor hx hd,← WithZero.exp_nsmul,← WithZero.exp_sub,
      Finsupp.smul_apply,Finsupp.sub_apply]
    congr 1
    rw [← smul_sub,sub_sub_sub_cancel_right]
  have heq : (p : K) * du / u - dx / x =
      (((p : K) * u^(p-1) * du - dx * (u^p / x)) / x) / (u^p / x) := by
    have hu' : u^(p-1) = u^p / u := by rw [eq_div_iff hu0,← pow_succ,Nat.sub_add_cancel hp]
    rw [hu']
    field_simp
  rw [heq,map_div₀,he]
  exact div_le_one_of_le₀ (hz v) zero_le

#print axioms variation_integral
end GlobalProof.FF.EulerGrowth
end
