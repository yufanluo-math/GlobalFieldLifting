module

public import Unconditional.CGExistsBoundDegSubFinrankL
public import Unconditional.FrobIndependence

@[expose] public section


/-!
# Functions used to count Frobenius congruences

For m a power of the characteristic, choose m+1 independent functions
with a common divisor of poles of degree at most m+O(1). A second use
of the Riemann inequality gives a relation over the m-th powers.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
open scoped Classical

variable {C E : Type} [Field C] [Field E] [Algebra C E] [IsFunctionField C E]

/-- Divisors whose degrees are in a fixed length interval. -/
theorem interval (v : Place C E) (a : ℕ) :
    ∃ D : Divisor C E, 0 ≤ D ∧ (a : ℤ) ≤ deg D ∧ deg D ≤ (a : ℤ) + v.deg := by
  let b := a / v.deg + 1
  refine ⟨Finsupp.single v (b : ℤ), ?_, ?_, ?_⟩
  · exact Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)
  · rw [deg_single]
    have e := Nat.div_add_mod a v.deg
    have e' := Nat.mod_lt a v.deg_pos
    have : a ≤ b * v.deg := by
      rw [mul_comm, show b = _ from rfl, Nat.mul_add, Nat.mul_one]
      omega
    exact_mod_cast this
  · rw [deg_single]
    have : b * v.deg ≤ a + v.deg := by
      dsimp [b]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast this

theorem sections (hc : algebraicClosure C E = ⊥) (v : Place C E) (m : ℕ) :
    ∃ (D : Divisor C E) (y : Fin (m+1) → E),
      0 ≤ D ∧ deg D ≤ (m : ℤ) + (genus C E + v.deg : ℕ) ∧
      LinearIndependent C y ∧ ∀ i, y i ∈ L D := by
  obtain ⟨D,hD,h1,h2⟩ := interval v (m + genus C E)
  have h := riemann_inequality hc D
  have hdim : m + 1 ≤ finrank C (L D) := by omega
  let B := finBasis C (L D)
  let f : Fin (m+1) → Fin (finrank C (L D)) := Fin.castLE hdim
  refine ⟨D,fun i => (B (f i)).val,hD,by omega,?_,fun i => (B (f i)).property⟩
  exact (B.linearIndependent.map' (L D).subtype (L D).ker_subtype).comp f
    (fun _ _ h => Fin.ext (congrArg (@Fin.val (finrank C (L D))) h))

theorem mulPow {D A : Divisor C E} {x z : E} (hx : x ∈ L D) (hz : z ∈ L A) (m : ℕ) :
    x * z^m ∈ L (D + m • A) := by
  intro v
  rw [map_mul, map_pow, Finsupp.add_apply, Finsupp.smul_apply, WithZero.exp_add,
    WithZero.exp_nsmul]
  exact mul_le_mul' (hx v) (pow_le_pow_left' (hz v) _)

set_option maxHeartbeats 500000 in
theorem auxiliarySpace (hc : algebraicClosure C E = ⊥) {D : Divisor C E} (hD : 0 ≤ D) (m : ℕ) :
    ∃ A : Divisor C E, finrank C (L (D + m • A)) < finrank C (L A) * (m+1) := by
  obtain ⟨v⟩ := Place.nonempty (k:=C) (K:=E)
  obtain ⟨A,hA,h1,-⟩ := interval v ((deg D).toNat + (m+1) * genus C E + 2)
  have hu := finrank_L_le_deg_add_one hc (add_nonneg hD (nsmul_nonneg hA m))
  rw [map_add, map_nsmul, nsmul_eq_mul] at hu
  have hl := riemann_inequality hc A
  have hl' := mul_le_mul_of_nonneg_left hl (show (0:ℤ) ≤ (m:ℤ) + 1 by positivity)
  have h0 := Int.self_le_toNat (deg D)
  refine ⟨A,?_⟩
  zify
  push_cast at h1
  nlinarith

variable [Finite C]

set_option maxHeartbeats 650000 in
theorem dependence (ℓ r : ℕ) [Fact ℓ.Prime] [CharP E ℓ]
    (hc : algebraicClosure C E = ⊥) {D : Divisor C E} (hD : 0 ≤ D)
    (y : Fin (ℓ^r+1) → E) (hy : ∀ i, y i ∈ L D) :
    ∃ c : Fin (ℓ^r+1) → E, (∃ i, c i ≠ 0) ∧ ∑ i, y i * c i ^ (ℓ^r) = 0 := by
  let m := ℓ^r
  obtain ⟨A, hA⟩ := auxiliarySpace hc hD m
  let T := L (D + m • A)
  let g : (Fin (m+1) → L A) → T := fun b =>
    ⟨∑ i, y i * (b i).val^m, T.sum_mem fun i _ => mulPow (hy i) (b i).property m⟩
  haveI : Finite T := Module.finite_of_finite C
  have hni : ¬ Function.Injective g := by
    intro h
    have h' := Nat.card_le_card_of_injective g h
    rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K:=C) (V:=L A),
      Module.natCard_eq_pow_finrank (K:=C) (V:=T), ← pow_mul] at h'
    have hC : 1 < Nat.card C := Finite.one_lt_card
    exact (pow_lt_pow_right₀ hC hA).not_ge h'
  obtain ⟨b,d,hbd,hne⟩ := Function.not_injective_iff.mp hni
  refine ⟨fun i => (b i).val - (d i).val, ?_, ?_⟩
  · by_contra! he
    exact hne (funext fun i => Subtype.ext (sub_eq_zero.mp (he i)))
  · have hpow (x z : E) : (x-z)^(ℓ^r) = x^(ℓ^r) - z^(ℓ^r) :=
      map_sub (iterateFrobenius E ℓ r) _ _
    simp only [hpow, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact congrArg Subtype.val hbd

#print axioms sections
#print axioms dependence
end GlobalProof.FF.Count
end
