module

public import GlobalProof.CGPlaceBasic

@[expose] public section


/-!
# Independence under high powers of Frobenius

Let C be the full constant field of L. For C-linearly independent functions yᵢ
and a fixed nonzero vector b over L, the sum ∑ bᵢ yᵢ^(ℓ^n) is nonzero for all
sufficiently large n. We give an elementary proof using a projection onto the
subfield of ℓ^a-th powers and induction on the number of coefficients.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField
open scoped Classical

variable {C L I : Type} [Field C] [Field L] [Algebra C L] [IsFunctionField C L]
  {ℓ : ℕ} [Fact ℓ.Prime] [CharP L ℓ]

/-- A function that has roots of every Frobenius order has no poles. -/
theorem constant_of_all_roots (ℓ : ℕ) [Fact ℓ.Prime] [CharP L ℓ]
    {x : L} (h : ∀ n : ℕ, x ∈ (iterateFrobenius L ℓ n).fieldRange) :
    IsAlgebraic C x := by
  rw [Place.isAlgebraic_iff_forall_mem]
  intro v
  by_cases hx : x = 0
  · exact hx ▸ zero_mem _
  rw [← v.ord_nonneg_iff hx]
  set a := (-v.ord x).toNat
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (h a)
  have hy' : (ℓ^a : ℕ) * v.ord y = v.ord x := by
    rw [← v.ord_pow, ← iterateFrobenius_def, hy]
  have hlarge : a < ℓ^a := Nat.lt_pow_self (Fact.out : Nat.Prime ℓ).one_lt
  by_cases hpos : 0 ≤ v.ord y
  · rw [← hy']
    positivity
  have := mul_le_mul_of_nonneg_left (show v.ord y ≤ -1 by omega)
    (show (0 : ℤ) ≤ ↑(ℓ^a : ℕ) by positivity)
  omega

/-- Project off the scalars, with kernel the subfield. -/
private theorem project (H : Subfield L) :
    ∃ f : L →ₗ[H] L, f 1 = 0 ∧ ∀ x : L, f x = 0 → x ∈ H := by
  let i := Algebra.linearMap H L
  have hi : Function.Injective i := (algebraMap H L).injective
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.id - i.comp r, ?_, ?_⟩
  · have hr' : r (1 : L) = 1 := by
      simpa [i] using DFunLike.congr_fun hr (1 : H)
    simp [hr', i]
  · intro x hx
    change x - i (r x) = 0 at hx
    rw [sub_eq_zero.mp hx]
    exact (r x).property

variable [Fintype I] [Finite C] [CharP C ℓ]

omit [IsFunctionField C L] in
private theorem independentPower (ℓ : ℕ) [Fact ℓ.Prime] [CharP C ℓ] [CharP L ℓ]
    {y : I → L} (hy : LinearIndependent C y) (n : ℕ) :
    LinearIndependent C (fun i => y i ^ (ℓ^n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  choose b hb using fun i => Finite.surjective_of_injective
    (iterateFrobenius C ℓ n).injective (c i)
  have e : ∑ i, b i • y i = 0 := by
    apply (iterateFrobenius L ℓ n).injective
    rw [map_sum, map_zero]
    simp only [Algebra.smul_def, map_mul, iterateFrobenius_def, ← map_pow]
    simpa only [Algebra.smul_def, show c = fun i => b i ^ (ℓ^n) from
      funext fun i => (hb i).symm] using h
  intro i
  rw [← hb, (Fintype.linearIndependent_iff.mp hy b e i), map_zero]

set_option maxHeartbeats 800000 in
theorem eventual_ne (ℓ : ℕ) [Fact ℓ.Prime] [CharP C ℓ] [CharP L ℓ]
    (hc : algebraicClosure C L = ⊥) {y : I → L} (hy : LinearIndependent C y)
    (c : I → L) (hn : ∃ i, c i ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∑ i, c i * y i ^ (ℓ^n) ≠ 0 := by
  suffices ∀ (s : Finset I) (b : I → L), (∀ i, b i ≠ 0 → i ∈ s) → (∃ i, b i ≠ 0) →
      ∃ N : ℕ, ∀ n ≥ N, ∑ i, b i * y i ^ (ℓ^n) ≠ 0 from
    this Finset.univ c (fun i _ => Finset.mem_univ i) hn
  intro s
  refine Finset.strongInductionOn s ?_
  · intro s ih
    rintro b hs ⟨j,hj⟩
    let d := fun i => (b j)⁻¹ * b i
    have hd : d j = 1 := inv_mul_cancel₀ hj
    have norm (n : ℕ) (h : ∑ i, b i * y i ^ (ℓ^n) = 0) :
        ∑ i, d i * y i ^ (ℓ^n) = 0 := by
      simp only [d, mul_assoc, ← Finset.mul_sum, h, mul_zero]
    by_cases hconst : ∀ i, IsAlgebraic C (d i)
    · choose e he using fun i => IntermediateField.mem_bot.mp
        (show d i ∈ (⊥ : IntermediateField C L) by
          rw [← hc, mem_algebraicClosure_iff]
          exact hconst i)
      refine ⟨0, fun n _ h => ?_⟩
      have heq : ∑ i, e i • y i ^ (ℓ^n) = 0 := by
        simpa only [Algebra.smul_def, he] using norm n h
      have hzero := Fintype.linearIndependent_iff.mp (independentPower ℓ hy n) e heq j
      have := he j
      rw [hd, hzero, map_zero] at this
      exact zero_ne_one this
    push Not at hconst
    obtain ⟨i, hi⟩ := hconst
    obtain ⟨a, ha⟩ := not_forall.mp (mt (constant_of_all_roots (C:=C) ℓ (x:=d i)) hi)
    let H := (iterateFrobenius L ℓ a).fieldRange
    obtain ⟨f, hf, hker⟩ := project H
    have hsm : ∀ k, f (d k) ≠ 0 → k ∈ s.erase j := by
      intro k hk
      refine Finset.mem_erase.mpr ⟨fun h => hk (by rw [h, hd, hf]), hs k ?_⟩
      intro h
      exact hk (by simp [d, h])
    obtain ⟨N, hN⟩ := ih (s.erase j) (Finset.erase_ssubset (hs j hj)) (fun k => f (d k))
      hsm ⟨i, fun h => ha (hker _ h)⟩
    refine ⟨max a N, fun n hle h => hN n (le_trans (le_max_right _ _) hle) ?_⟩
    have han := le_trans (le_max_left _ _) hle
    have ht (k : I) : y k ^ (ℓ^n) ∈ H := by
      refine RingHom.mem_fieldRange.mpr ⟨y k ^ (ℓ^(n-a)), ?_⟩
      rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel han]
    have hm (k : I) : f (d k * y k ^ (ℓ^n)) = f (d k) * y k ^ (ℓ^n) := by
      let u : H := ⟨_, ht k⟩
      rw [mul_comm, mul_comm (f _)]
      exact f.map_smul u (d k)
    have hh := congrArg f (norm n h)
    rwa [map_sum, map_zero, Finset.sum_congr rfl (fun k _ => hm k)] at hh

#print axioms eventual_ne
end GlobalProof.FF.Count
end
