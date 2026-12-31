module

public import TraceZeroOddSemilinearWordTest433
public import TraceZeroTransvectionWord433
public import TraceZeroElementaryOrbitSpan433

@[expose] public section


/-! The odd-characteristic semilinear elimination on the original
trace-zero matrices and scalar quotient. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "Directions" => { P : Mat // P * P = 0 }

theorem traceZeroOddSemilinear_annihilates_word433 {m n : ℕ}
    (i₀ : I) (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m) (B : sl →ₛₗ[τ] Q)
    (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (N : sl) (hN : (N : Mat) ∈ traceZeroMatrixRoots I k)
    (P : Fin n → Directions) (t : Fin n → k) :
    quotientScalarsEquivTraceDual i₀ (B N) (traceZeroTransvectionWordEval433 P t N) = 0 := by
  let A := fun r => traceZeroTransvectionWordCoeff433 P r N
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  have hEval (x : Fin n → k) :
      traceZeroTransvectionWordEval433 P x N = traceZeroWordPolynomialEval433 A x :=
    traceZeroTransvectionWord_expansion433 P x N
  have hTest (x : Fin n → k) :
      e (B (traceZeroWordPolynomialEval433 A x)) (traceZeroWordPolynomialEval433 A x) = 0 := by
    rw [← hEval]
    let Y := traceZeroTransvectionWordEval433 P x N
    have hY := traceZeroTransvectionWord_is_root433 n P x N hN
    exact (traceZeroRootTangentAnnihilator433 i₀ Y (B Y)).mp (hB Y hY) Y rfl
  have h₀ : A (fun _ => 0) = N := traceZeroTransvectionWord_constant433 P N
  have hz (l : Fin n → Fin 3) : e (B N) (A l) = 0 := by
    rw [← h₀]
    exact traceZeroOddSemilinearWordPairCoefficients433 i₀ hm hcard τ hτ B A hTest (fun _ => 0) l
  change e (B N) (traceZeroTransvectionWordEval433 P t N) = 0
  rw [hEval, traceZeroWordPolynomialEval433]
  simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero]

theorem traceZeroOddSemilinear_kills_root433 {m : ℕ}
    (i₀ : I) (h₂ : (2 : k) ≠ 0) (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m) (B : sl →ₛₗ[τ] Q)
    (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range)
    (N : sl) (hN : (N : Mat) ∈ traceZeroMatrixRoots I k) : B N = 0 := by
  let U : Set Mat := {Y | ∃ (n : ℕ) (P : Fin n → Directions) (t : Fin n → k),
    (traceZeroTransvectionWordEval433 P t N : Mat) = Y}
  let S := Submodule.span k U
  have hNin : (N : Mat) ∈ S := Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, rfl⟩
  have hNne : (N : Mat) ≠ 0 := by
    intro h
    have hr := hN.2.1
    rw [h, Matrix.rank_zero] at hr
    omega
  have hStable (i j : I) (hij : i ≠ j) (Y : sl) (hY : (Y : Mat) ∈ S) (t : k) :
      ((1 : Mat) + t • Matrix.single i j 1) * (Y : Mat) * (1 - t • Matrix.single i j 1) ∈ S := by
    let P₀ : Directions := ⟨Matrix.single i j 1, Matrix.single_mul_single_of_ne 1 i j i hij.symm 1⟩
    let L := (LinearMap.mulRight k ((1 : Mat) - t • P₀.val)).comp
      (LinearMap.mulLeft k ((1 : Mat) + t • P₀.val))
    have hMap : Submodule.map L S ≤ S := by
      change Submodule.map L (Submodule.span k U) ≤ S
      rw [Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨Z, ⟨n, P, x, hZ⟩, rfl⟩
      apply Submodule.subset_span
      refine ⟨n + 1, Fin.cons P₀ P, Fin.cons t x, ?_⟩
      rw [traceZeroTransvectionWord_head433]
      simp only [Fin.cons_zero, Fin.tail_cons, hZ, L, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    exact hMap ⟨Y, hY, rfl⟩
  have hSpan := traceZeroElementaryStable_contains433 i₀ h₂ S N hNin hNne hN.2.2 hStable
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  have hZero : S ≤ Submodule.map (sl).subtype (e (B N)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, P, t, rfl⟩
    refine ⟨traceZeroTransvectionWordEval433 P t N, ?_, rfl⟩
    exact traceZeroOddSemilinear_annihilates_word433 i₀ hm hcard τ hτ B hB N hN P t
  apply e.injective
  rw [map_zero]
  ext Y
  obtain ⟨Z, hZ, hz⟩ := hZero (hSpan Y.property)
  have heq : Z = Y := Subtype.ext hz
  exact heq ▸ hZ

#print axioms traceZeroOddSemilinear_annihilates_word433
#print axioms traceZeroOddSemilinear_kills_root433

end LiftingAudit
