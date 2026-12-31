module

public import Unconditional.GlobalNormCharacters
public import Unconditional.GlobalNormPositive

@[expose] public section


/-!
# Rotation of the finite Euler product

The degree twists have bounded degrees if the original character is
nontrivial on degree zero. Their product, however, agrees modulo
X^(N+1) with a natural-number polynomial having a positive coefficient
in arbitrarily large degree.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [Finite k]
  {m : ℕ} [NeZero m] {B : Type} [Field B] {z : B} (hz : IsPrimitiveRoot z m)
  (χ : Pic k K →+ Additive Bˣ) (N : ℕ)

def twistedProduct : B[X] := ∏ i ∈ range m, series (twist hz χ i) N

theorem twisted_degree (J : ℕ)
    (uniform : ∀ x y : Pic k K, (J : ℤ) ≤ Pic.deg x →
      Pic.deg x = Pic.deg y → Nat.card (effectiveClass x) = Nat.card (effectiveClass y))
    (a : Pic k K) (ha : Pic.deg a = 0) (ne : χ a ≠ 0) :
    (twistedProduct hz χ N).natDegree ≤ m * J := by
  apply (natDegree_prod_le _ _).trans
  have he (i : ℕ) (_ : i ∈ range m) : (series (twist hz χ i) N).natDegree ≤ J :=
    series_degree _ N J uniform a ha (by rw [twist_zero hz χ i a ha]; exact ne)
  exact (Finset.sum_le_sum he).trans (by simp)

def lengthAt (m : ℕ) (v : Place k K) := v.deg * period m v.deg

omit [Finite k] in
theorem length_pos (v : Place k K) : 0 < lengthAt m v :=
  Nat.mul_pos v.deg_pos (period_pos _)

variable (k K) in
def positiveProduct (m N : ℕ) : ℕ[X] :=
  ∏ v ∈ primes (k := k) (K := K) N, geometric N (lengthAt m v) ^ (m.gcd v.deg)

variable (k K) in
def denominator {R : Type} [CommRing R] (m N : ℕ) (x : R) : R :=
  ∏ v ∈ primes (k := k) (K := K) N, (1 - x^lengthAt m v) ^ (m.gcd v.deg)

theorem positive_large (v : Place k K) (hs : v.deg ≤ N) (hd : lengthAt m v ∣ N) :
    0 < (positiveProduct k K m N).coeff N := by
  have hv : v ∈ primes N := by
    apply Finset.mem_biUnion.mpr
    refine ⟨atPrime v,(mem_effective _ _).mpr ⟨at_nonneg _,?_⟩,?_⟩
    · rw [atPrime,deg_single,one_mul]
      exact Int.ofNat_le.mpr hs
    · simp [atPrime]
  exact coeff_positive_product (s := primes N) (fun w : Place k K =>
    geometric N (lengthAt m w) ^ (m.gcd w.deg))
    (fun w => coeff_power_pos (geometric_zero N _) _) hv
    (coeff_positive_power (geometric_zero N _) (geometric_top (length_pos v) hd)
      (Nat.gcd_pos_of_pos_left _ (NeZero.pos m)))

variable {R : Type} [CommRing R] (f : B →+* R) (x : R)

variable (k K) in
theorem positive_inverse (hx : x^(N+1) = 0) :
    eval₂RingHom (Nat.castRingHom R) x (positiveProduct k K m N) *
      denominator k K m N x = 1 := by
  rw [positiveProduct,denominator,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v _
  rw [map_pow,← mul_pow,geometric_inverse x (length_pos v) hx,one_pow]

theorem twisted_inverse
    (h : ∀ v : Place k K, mass χ (atPrime v)^period m v.deg = 1)
    (hx : x^(N+1) = 0) :
    eval₂RingHom f x (twistedProduct hz χ N) * denominator k K m N x = 1 := by
  let T : Finset (Place k K) := primes N
  let w (i : ℕ) (v : Place k K) := 1 - f (mass (twist hz χ i) (atPrime v)) * x^v.deg
  have den : denominator k K m N x = ∏ i ∈ range m, ∏ v ∈ T, w i v := by
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro v _
    unfold w
    simp only [twist_prime]
    exact (factor_norm hz f x v.deg (h v)).symm
  rw [twistedProduct,map_prod,den,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  rw [series_eval]
  exact product_eq_one (twist hz χ i) f x N hx

theorem twisted_positive
    (h : ∀ v : Place k K, mass χ (atPrime v)^period m v.deg = 1)
    (hx : x^(N+1) = 0) :
    eval₂RingHom f x (twistedProduct hz χ N) =
      eval₂RingHom (Nat.castRingHom R) x (positiveProduct k K m N) := by
  have h1 := twisted_inverse hz χ N f x h hx
  have h2 := positive_inverse (m := m) (N := N) k K x hx
  exact (mul_one _).symm.trans ((congrArg (fun a =>
    eval₂RingHom f x (twistedProduct hz χ N) * a) h2.symm).trans
      (by rw [mul_comm _ (denominator k K m N x),← mul_assoc,h1,one_mul]))

#print axioms twisted_positive
end GlobalProof.FF.Kummer.Norm
end
