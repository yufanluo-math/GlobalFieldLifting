module

public import Unconditional.CGDivisorDegree
public import NewProof.MovingNumberCancel

@[expose] public section


/-! A finite form of the product formula. We sum over the specified
primes as soon as all the other local terms vanish modulo m.
The specified set need not contain the full support of the divisor. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField NewProof.Moving.Number NewProof.Selmer
set_option maxRecDepth 9000
set_option maxHeartbeats 1300000

theorem weighted_sum {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
    {V : Type} [Fintype V] (v : V → Place k K) (hv : Function.Injective v)
    (x : K) (m : ℕ) [NeZero m]
    (cut : ∀ w : Place k K, w ∉ Set.range v →
      embed m ((w.ord x : ZMod m) * w.deg) = 0) :
    ∑ i, embed m (((v i).ord x : ZMod m) * (v i).deg) = 0 := by
  classical
  let f (w : Place k K) := embed m ((w.ord x : ZMod m) * w.deg)
  let D : Divisor k K := divisor x
  have total : ∑ w ∈ D.support, f w = 0 := by
    have h := Divisor.deg_divisor (k:=k) x
    rw [Divisor.deg_eq_sum] at h
    have he := congrArg (fun a : ℤ => embed m (a : ZMod m)) h
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero,map_sum,map_zero] at he
    exact he
  let S := Finset.univ.image v
  have hs : ∑ i, f (v i) = ∑ w ∈ S, f w := (Finset.sum_image hv.injOn).symm
  have h₁ : ∑ w ∈ S, f w = ∑ w ∈ S ∪ D.support, f w := by
    apply Finset.sum_subset Finset.subset_union_left
    intro w _ hw
    exact cut w (by rintro ⟨i,rfl⟩; exact hw (Finset.mem_image_of_mem v (Finset.mem_univ i)))
  have h₂ : ∑ w ∈ D.support, f w = ∑ w ∈ S ∪ D.support, f w := by
    apply Finset.sum_subset Finset.subset_union_right
    intro w _ hw
    have h : w.ord x = 0 := Finsupp.notMem_support_iff.mp hw
    unfold f
    rw [h,Int.cast_zero,zero_mul,map_zero]
  exact hs.trans (h₁.trans (h₂.symm.trans total))

#print axioms weighted_sum
end GlobalProof.FF.Brauer
end
