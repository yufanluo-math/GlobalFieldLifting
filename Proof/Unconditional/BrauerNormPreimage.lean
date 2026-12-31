module

public import Unconditional.BrauerNormDiv

@[expose] public section


/-! The local vanishing condition supplies a divisor whose orbit sum is
the divisor of the given scalar. -/
noncomputable section
namespace GlobalProof.FF.Brauer.ConstantExtension
open GroundTheory.FunctionField NewProof.Moving.Number
set_option Elab.async false
set_option maxRecDepth 7600
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 110000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [FiniteDimensional K E] {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
include M

omit [IsScalarTower k K E] in
theorem multiple (d : ℕ) (t : ℤ) (h : embed m ((t : ZMod m) * d) = 0) :
    ((m / Nat.gcd m d : ℕ) : ℤ) ∣ t := by
  have ht : (M.frob ^ d) ^ t = 1 := by
    apply M.coord.injective
    apply Multiplicative.toAdd.injective
    rw [map_zpow,toAdd_zpow,zsmul_eq_mul,pow_frob,map_one,toAdd_one]
    exact embed_inj m (h.trans (map_zero _).symm)
  simpa only [orderOf_pow,M.frob_order] using orderOf_dvd_iff_zpow_eq_one.mpr ht

variable [IsGalois K E] [IsFunctionField k E] [Infinite K]
  (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
  (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
include k₀ full

theorem prime_preimage (v : Place k K) :
    ∃ P : Divisor k E, normDiv K P =
      pull E (Finsupp.single v ((m / Nat.gcd m v.deg : ℕ) : ℤ) : Divisor k K) := by
  obtain ⟨b,rfl⟩ := (placesEquiv k K).surjective v
  let a := base b
  let w := M.above a
  refine ⟨Finsupp.single w 1,?_⟩
  rw [normDiv_prime,M.below_above,M.stabilizer_card k₀ full]
  rfl

theorem divisor_preimage (x : K)
    (h : ∀ v : FinPrime K,
      embed m (((intrinsicPrime k v).ord x : ZMod m) * (intrinsicPrime k v).deg) = 0) :
    ∃ A : Divisor k E, normDiv K A = divisor (algebraMap K E x) := by
  let D : Divisor k K := divisor x
  have all (v : Place k K) : ∃ B : Divisor k E, normDiv K B = pull E (Finsupp.single v (D v)) := by
    obtain ⟨P,hP⟩ := M.prime_preimage k₀ full v
    have he : embed m ((D v : ZMod m) * v.deg) = 0 := h ((placesEquiv k K).symm v)
    obtain ⟨n,hn⟩ := M.multiple v.deg (D v) he
    refine ⟨n • P,?_⟩
    rw [map_zsmul,hP,← map_zsmul,Finsupp.smul_single,zsmul_eq_mul,Int.cast_id,
      mul_comm n,← hn]
  choose B hB using all
  refine ⟨∑ v ∈ D.support, B v,?_⟩
  rw [map_sum,← M.pull_divisor]
  simp only [hB,← map_sum]
  exact congrArg (pull E) (Finsupp.sum_single D)

#print axioms prime_preimage
#print axioms divisor_preimage
end GlobalProof.FF.Brauer.ConstantExtension
end
