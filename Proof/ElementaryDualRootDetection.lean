module

public import SignedSwapRootTransport

@[expose] public section


noncomputable section

namespace LiftingAudit.ElementaryDualRootDetection

open Matrix ElementaryRootConjugation SignedSwapRootTransport

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

local notation "Mat" => Matrix I I R
local notation "Word" => List (TransvectionStruct I R)

/-- The trace-zero lattice in its literal matrix model. -/
abbrev traceZero (I R : Type*) [Fintype I] [CommRing R] :=
  LinearMap.ker (Matrix.traceLinearMap I R R)

/-- Conjugates by all finite words in the integral transvections. -/
def elementaryOrbit (A : Mat) : Set Mat := Set.range fun U : Word => conjugateMatrix (word U) A

private def wordConjugation (U : Word) : Mat →ₗ[R] Mat where
  toFun := conjugateMatrix (word U)
  map_add' _ _ := by simp [conjugateMatrix, mul_add, add_mul]
  map_smul' := conjugate_smul (word U)

private theorem preserves_span (A : Mat) (U : Word) {X : Mat}
    (hX : X ∈ Submodule.span R (elementaryOrbit A)) :
    conjugateMatrix (word U) X ∈ Submodule.span R (elementaryOrbit A) := by
  let W := Submodule.span R (elementaryOrbit A)
  have hle : W ≤ W.comap (wordConjugation U) := by
    apply Submodule.span_le.mpr
    rintro Y ⟨V, rfl⟩
    change conjugateMatrix (word U) (conjugateMatrix (word V) A) ∈ W
    rw [← conjugate_mul, ← word_append]
    exact Submodule.subset_span ⟨U ++ V, rfl⟩
  exact hle hX

/-- The elementary orbit of a single off-diagonal root spans the
whole trace-zero lattice over the base ring, including at two. -/
theorem span_elementaryOrbit_eq_traceZero {a b : I} (hab : a ≠ b) :
    Submodule.span R (elementaryOrbit (single a b 1 : Mat)) = traceZero I R := by
  let W := Submodule.span R (elementaryOrbit (single a b 1 : Mat))
  have offdiag (i j : I) (hij : i ≠ j) (t : R) : (single i j t : Mat) ∈ W := by
    obtain ⟨U, c, hc, he, -, -⟩ := exists_word_transport (R := R) hab hij
    have hU : (single i j c : Mat) ∈ W := Submodule.subset_span ⟨U, he⟩
    obtain ⟨u, rfl⟩ := hc
    have ht : (t * (↑(u⁻¹) : R)) • (single i j (↑u : R) : Mat) = single i j t := by
      rw [Matrix.smul_single, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [← ht]
    exact W.smul_mem _ hU
  have diagdiff (i j : I) (t : R) : (single i i t - single j j t : Mat) ∈ W := by
    by_cases hij : i = j
    · subst j
      rw [sub_self]
      exact W.zero_mem
    let U : Word := [⟨i, j, hij, 1⟩]
    have hU := preserves_span (single a b 1 : Mat) U (offdiag j i (Ne.symm hij) 1)
    change conjugateMatrix (word [⟨i, j, hij, 1⟩]) (single j i 1) ∈ W at hU
    rw [word_single, conjugate_reverse_root (Ne.symm hij)] at hU
    have hd : (single i i 1 - single j j 1 : Mat) ∈ W := by
      have h := W.add_mem (W.sub_mem hU (offdiag j i (Ne.symm hij) 1)) (offdiag i j hij 1)
      convert h using 1
      abel
    have ht := W.smul_mem t hd
    rwa [smul_sub, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one] at ht
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro Y ⟨U, rfl⟩
    apply LinearMap.mem_ker.mpr
    change (conjugateMatrix (word U) (single a b 1 : Mat)).trace = 0
    rw [trace_conjugate, Matrix.trace_single_eq_of_ne _ _ _ hab]
  · intro X hX
    have htr : X.trace = 0 := LinearMap.mem_ker.mp hX
    have hremove (Y : Mat) : Y - single a a Y.trace ∈ W := by
      induction Y using Matrix.induction_on' with
      | h_zero => simp
      | h_add Y Z hY hZ =>
        rw [Matrix.trace_add, Matrix.single_add, add_sub_add_comm]
        exact W.add_mem hY hZ
      | h_std_basis i j r =>
        by_cases hij : i = j
        · subst j
          rw [Matrix.trace_single_eq_same]
          exact diagdiff i a r
        · rw [Matrix.trace_single_eq_of_ne _ _ _ hij, Matrix.single_zero, sub_zero]
          exact offdiag i j hij r
    simpa [htr] using hremove X

/-- Subtract the trace in a fixed diagonal slot to project onto the
literal trace-zero lattice, without dividing by the dimension. -/
def traceZeroProjection (a : I) : Mat →ₗ[R] traceZero I R where
  toFun X := ⟨X - single a a X.trace, LinearMap.mem_ker.mpr (by
    change (X - single a a X.trace).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_single_eq_same, sub_self])⟩
  map_add' X Y := Subtype.ext (by
    change (X + Y) - single a a ((X + Y).trace) =
      (X - single a a X.trace) + (Y - single a a Y.trace)
    rw [Matrix.trace_add, Matrix.single_add, add_sub_add_comm])
  map_smul' r X := Subtype.ext (by
    change (r • X) - single a a ((r • X).trace) = r • (X - single a a X.trace)
    rw [Matrix.trace_smul, smul_sub, Matrix.smul_single])

theorem traceZeroProjection_fix (a : I) (X : traceZero I R) : traceZeroProjection a X.1 = X := by
  apply Subtype.ext
  change X.1 - single a a X.1.trace = X.1
  have h : X.1.trace = 0 := LinearMap.mem_ker.mp X.2
  rw [h, Matrix.single_zero, sub_zero]

/-- Every nonzero integral functional on the trace-zero lattice
detects an elementary conjugate of the chosen root. -/
theorem exists_elementary_dual_test {a b : I} (hab : a ≠ b)
    (ℓ : traceZero I R →ₗ[R] R) (hℓ : ℓ ≠ 0) :
    ∃ U : Word, ℓ ⟨conjugateMatrix (word U) (single a b 1), LinearMap.mem_ker.mpr (by
      change (conjugateMatrix (word U) (single a b 1 : Mat)).trace = 0
      rw [trace_conjugate, Matrix.trace_single_eq_of_ne _ _ _ hab])⟩ ≠ 0 := by
  by_contra! hv
  apply hℓ
  let f := ℓ.comp (traceZeroProjection a)
  have he : Submodule.span R (elementaryOrbit (single a b 1 : Mat)) ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U, rfl⟩
    apply LinearMap.mem_ker.mpr
    let Y : traceZero I R := ⟨conjugateMatrix (word U) (single a b 1), LinearMap.mem_ker.mpr (by
      change (conjugateMatrix (word U) (single a b 1 : Mat)).trace = 0
      rw [trace_conjugate, Matrix.trace_single_eq_of_ne _ _ _ hab])⟩
    change ℓ (traceZeroProjection a Y.1) = 0
    rw [traceZeroProjection_fix]
    exact hv U
  rw [span_elementaryOrbit_eq_traceZero hab] at he
  apply LinearMap.ext
  intro X
  have h := LinearMap.mem_ker.mp (he X.2)
  change ℓ (traceZeroProjection a X.1) = 0 at h
  rw [traceZeroProjection_fix] at h
  exact h

#print axioms span_elementaryOrbit_eq_traceZero
#print axioms exists_elementary_dual_test

end LiftingAudit.ElementaryDualRootDetection
