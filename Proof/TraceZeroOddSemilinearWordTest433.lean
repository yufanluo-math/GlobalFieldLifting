module

public import FiniteFieldMixedBilinearGrid433
public import TraceZeroRootTangentAnnihilator433

@[expose] public section


/-! The odd semilinear word test on the literal matrix and scalar
quotient spaces kills every coefficient once the word coefficients
span the original trace-zero space. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

def traceZeroWordPolynomialEval433 {n : ℕ} (A : (Fin n → Fin 3) → sl) (x : Fin n → k) : sl :=
  ∑ r, (∏ i, x i ^ (r i).val) • A r

theorem traceZeroOddSemilinearWordPairCoefficients433 {m n : ℕ}
    (i₀ : I) (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (A : (Fin n → Fin 3) → sl)
    (hTest : ∀ x : Fin n → k,
      quotientScalarsEquivTraceDual i₀ (B (traceZeroWordPolynomialEval433 A x))
        (traceZeroWordPolynomialEval433 A x) = 0) :
    ∀ r l, quotientScalarsEquivTraceDual i₀ (B (A r)) (A l) = 0 := by
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  have hmap (x : Fin n → k) :
      B (traceZeroWordPolynomialEval433 A x) = ∑ r, (∏ i, x i ^ ((r i).val * m)) • B (A r) := by
    rw [traceZeroWordPolynomialEval433, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smulₛₗ, hτ, ← Finset.prod_pow]
    simp only [pow_mul]
  apply finiteFieldMixedBilinear_coeff_zero433 hm hcard e.toLinearMap (fun r => B (A r)) A
  intro x
  rw [← hmap]
  exact hTest x

theorem traceZeroOddSemilinearWordTest433 {m n : ℕ}
    (i₀ : I) (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (A : (Fin n → Fin 3) → sl)
    (hspan : Submodule.span k (Set.range A) = ⊤)
    (hTest : ∀ x : Fin n → k,
      quotientScalarsEquivTraceDual i₀ (B (traceZeroWordPolynomialEval433 A x))
        (traceZeroWordPolynomialEval433 A x) = 0) :
    ∀ r, B (A r) = 0 := by
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  have hCoeff := traceZeroOddSemilinearWordPairCoefficients433 i₀ hm hcard τ hτ B A hTest
  intro r
  apply e.injective
  rw [map_zero]
  apply LinearMap.ext
  intro X
  have hle : Submodule.span k (Set.range A) ≤ (e (B (A r))).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, rfl⟩
    exact hCoeff r l
  rw [hspan] at hle
  exact hle (show X ∈ (⊤ : Submodule k sl) from trivial)

#print axioms traceZeroOddSemilinearWordPairCoefficients433
#print axioms traceZeroOddSemilinearWordTest433

end LiftingAudit
