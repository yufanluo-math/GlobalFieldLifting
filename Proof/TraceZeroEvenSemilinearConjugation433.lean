module

public import TraceZeroEvenSemilinearLinearTerm433
public import TraceZeroTransvectionPreservesRoot433

@[expose] public section


/-! Elementary conjugation of the actual root and centralizer in the
linear-coefficient test for a nonconstant Frobenius component. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

theorem traceZeroQuotientBracket_pair433 (i₀ : I) (C P : sl) (A : Q) :
    quotientScalarsEquivTraceDual i₀ (traceZeroScalarQuotientBracket (P : Mat) A) C =
      quotientScalarsEquivTraceDual i₀ A (traceZeroMatBracket433 C P) := by
  obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) A
  change quotientScalarsEquivTraceDual i₀ (Submodule.Quotient.mk ((P : Mat) * Z - Z * (P : Mat))) C =
    quotientScalarsEquivTraceDual i₀ (Submodule.Quotient.mk Z) (traceZeroMatBracket433 C P)
  simp only [quotientScalarsEquivTraceDual_apply, traceZeroMatBracket433, mul_sub, sub_mul,
    Matrix.trace_sub, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle (C : Mat) Z (P : Mat)]

theorem traceZeroConjugationSum_eq433 (P : Mat) (hP : P * P = 0) (C : sl) (t : k) :
    ((∑ j : Fin 3, t ^ j.val • traceZeroConjugationCoefficient433 P hP j C : sl) : Mat) =
      (1 + t • P) * (C : Mat) * (1 - t • P) := by
  rw [traceZeroConjugationCoefficient_eval433 P hP C t]
  simp only [Submodule.coe_sum, Submodule.coe_smul]

theorem traceZeroConjugation_eq_linear433 (P : Mat) (hP : P * P = 0) (N : sl)
    (hPNP : P * (N : Mat) * P = 0) (t : k) :
    ((N + t • traceZeroConjugationCoefficient433 P hP 1 N : sl) : Mat) =
      (1 + t • P) * (N : Mat) * (1 - t • P) := by
  rw [traceZeroConjugationCoefficient_eval433 P hP N t, Fin.sum_univ_three]
  change (N : Mat) + t • (P * (N : Mat) - (N : Mat) * P) =
    t ^ (0 : ℕ) • (N : Mat) + t ^ (1 : ℕ) • (P * (N : Mat) - (N : Mat) * P) +
      t ^ (2 : ℕ) • (-(P * (N : Mat) * P))
  rw [pow_zero, one_smul, pow_one, hPNP, neg_zero, smul_zero, add_zero]

theorem traceZeroEvenSemilinearBracketTangent433 [Fintype k] {m : ℕ}
    (i₀ : I) (hm : 2 ≤ m) (hcard : m + 2 < Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m) (B : sl →ₛₗ[τ] Q)
    (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (N P : sl) (hN : (N : Mat) ∈ traceZeroMatrixRoots I k)
    (hP : (P : Mat) * (P : Mat) = 0) (hPNP : (P : Mat) * (N : Mat) * (P : Mat) = 0) :
    traceZeroScalarQuotientBracket (P : Mat) (B N) ∈ (traceZeroScalarQuotientBracket (N : Mat)).range := by
  apply (traceZeroRootTangentAnnihilator433 i₀ N _).mpr
  intro C hC
  let Cc := fun j => traceZeroConjugationCoefficient433 (P : Mat) hP j C
  let D := traceZeroConjugationCoefficient433 (P : Mat) hP 1 N
  have hTest (t : k) : quotientScalarsEquivTraceDual i₀ (B (N + t • D))
      (∑ j, t ^ (j : Fin 3).val • Cc j) = 0 := by
    have hNd := traceZeroConjugation_eq_linear433 (P : Mat) hP N hPNP t
    have hCd := traceZeroConjugationSum_eq433 (P : Mat) hP C t
    have hRoot : ((N + t • D : sl) : Mat) ∈ traceZeroMatrixRoots I k := by
      rw [hNd]
      exact traceZeroTransvectionPreservesRoot433 (P : Mat) (N : Mat) hP hN t
    refine (traceZeroRootTangentAnnihilator433 i₀ (N + t • D) _).mp (hB _ hRoot) _ ?_
    rw [hNd, hCd]
    let L := (1 : Mat) + t • (P : Mat)
    let R := (1 : Mat) - t • (P : Mat)
    have hRL : R * L = 1 := by
      simpa only [L, R, neg_smul, sub_eq_add_neg, neg_neg] using
        matrixSquareZeroTransvectionInverse433 (P : Mat) hP (-t)
    calc
      _ = L * ((C : Mat) * ((R * L) * (N : Mat))) * R := by simp only [L, R, Matrix.mul_assoc]
      _ = L * ((N : Mat) * ((R * L) * (C : Mat))) * R := by rw [hRL, one_mul, one_mul, hC]
      _ = _ := by simp only [L, R, Matrix.mul_assoc]
  have hcoeff := traceZeroEvenSemilinearLinearTerm433 i₀ hm hcard τ hτ B N D Cc hTest
  have hsign : traceZeroMatBracket433 C P = -Cc 1 := by
    apply Subtype.ext
    exact (neg_sub _ _).symm
  rw [traceZeroQuotientBracket_pair433, hsign, map_neg, hcoeff, neg_zero]

#print axioms traceZeroQuotientBracket_pair433
#print axioms traceZeroConjugationSum_eq433
#print axioms traceZeroConjugation_eq_linear433
#print axioms traceZeroEvenSemilinearBracketTangent433

end LiftingAudit
