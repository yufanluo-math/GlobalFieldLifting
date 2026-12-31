module

public import Unconditional.EulerInertia
public import Unconditional.EulerUniformGenus
public import GlobalProof.CGPlaces

@[expose] public section


/-!
# Uniformly many primes above a fixed set in constant extensions

For each excluded prime choose one function with a pole there. The
sum of the polar degrees uniformly bounds the number of primes that
need to be excluded after extending the constants. We do not use a
splitting formula for primes.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false

theorem support_card {k M : Type} [Field k] [Field M] [Algebra k M] [IsFunctionField k M]
    (D : Divisor k M) (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  rw [deg_eq_sum]
  calc
    _ = ∑ _ ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have h0 : 0 ≤ D v := Finsupp.le_def.mp h v
      have h1 := Finsupp.mem_support_iff.mp hv
      have h2 := v.deg_pos
      exact Int.add_one_le_of_lt (mul_pos (by omega) (by omega))

variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F L] [Algebra K L]
    [IsFunctionField F L]

theorem support_uniform (F L : Type) [Field F] [Field L] [Algebra F L]
    [Algebra K L] [IsFunctionField F L] (S : Finset (FinPrime K)) :
    ∃ s : ℕ, ∀ (k M : Type) [Field k] [Finite k] [Field M] [Algebra K M]
      [Algebra.IsAlgebraic K M] [Algebra F M] [Algebra k M] [Algebra F k]
      [IsScalarTower F k M] [IsFunctionField k M] (f : L →ₐ[F] M),
      (∀ z, f (algebraMap K L z) = algebraMap K M z) →
      IntermediateField.adjoin k (Set.range f) = ⊤ →
      ∃ U : Finset (Place k M), U.card ≤ s ∧
        ∀ v : FinPrime M, intrinsicPrime k v ∉ U → below K v ∉ S := by
  classical
  have h (v : FinPrime K) : ∃ x : K, x ∉ v.val := by
    by_contra! h
    exact v.property (top_unique (fun x _ => h x))
  choose x hx using h
  let b (v : FinPrime K) := algebraMap K L (x v)
  let t (v : FinPrime K) := (deg (poleDivisor (b v) : Divisor F L)).toNat
  refine ⟨∑ v ∈ S, t v,?_⟩
  intro k M _ _ _ _ _ _ _ _ _ _ f hf hg
  let d (v : FinPrime K) : Divisor k M := poleDivisor (f (b v))
  let u (v : FinPrime K) := (d v).support
  refine ⟨S.biUnion u,?_,?_⟩
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    have hd := support_card (d v) (poleDivisor_nonneg _)
    exact Int.toNat_le_toNat (hd.trans (pole_compositum f hg (b v))) |>.trans'
      (by simp [u])
  · intro v hu hv
    apply hu
    apply Finset.mem_biUnion.mpr
    refine ⟨below K v,hv,?_⟩
    rw [show u _ = _ from rfl,Finsupp.mem_support_iff]
    let w := intrinsicPrime k v
    let z := f (b (below K v))
    have hn : z ∉ w.ring := by
      unfold z b
      rw [hf]
      exact hx (below K v)
    have hz : z ≠ 0 := fun he => hn (he.symm ▸ w.ring.zero_mem)
    have hneg : w.ord z < 0 := lt_of_not_ge (fun h => hn ((w.ord_nonneg_iff hz).mp h))
    change (poleDivisor z : Divisor k M) w ≠ 0
    rw [poleDivisor_apply]
    omega

#print axioms support_uniform
end GlobalProof.FF.EulerGrowth
end
