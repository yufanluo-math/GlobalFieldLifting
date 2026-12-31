module

public import TraceZeroEvenConjugateRootLine433
public import FiniteFieldEvenFrobeniusBounds433

@[expose] public section


/-! Compare the two coefficients of the original root pencil in the
scalar quotient, using its two off-diagonal coordinates. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "E[" i "," j "]" => (Matrix.single i j (1 : k) : Mat)

def traceZeroQuotientEntry433 (i j : I) (hij : i ≠ j) : Q →ₗ[k] k := by
  let f : Mat →ₗ[k] k :=
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply (traceZeroScalarLine k I).liftQ f
  apply Submodule.span_le.mpr
  rintro Z rfl
  exact LinearMap.mem_ker.mpr (Matrix.one_apply_ne hij)

theorem traceZeroQuotientEntry_apply433 (i j : I) (hij : i ≠ j) (A : Mat) :
    traceZeroQuotientEntry433 i j hij (q A) = A i j := rfl

theorem traceZeroEvenElementaryRootZero433 [Fintype k] {m : ℕ}
    (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0) (hm : 2 ≤ m)
    (hcard : m + 2 < Fintype.card k) (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) (i j : I) (hij : i ≠ j) :
    B (traceZeroElementaryMatrix433 i j hij) = 0 := by
  obtain ⟨l, hli, hlj⟩ := matrix_exists_third_index433 hn hij
  let N := traceZeroElementaryMatrix433 (k := k) i j hij
  let W := traceZeroElementaryMatrix433 (k := k) i l hli.symm
  let P := E[j, l]
  obtain ⟨a, ha⟩ := traceZeroEvenElementaryRootLine433 hn h₂ hm hcard τ hτ B hB i j hij
  obtain ⟨b, hb⟩ := traceZeroEvenElementaryRootLine433 hn h₂ hm hcard τ hτ B hB i l hli.symm
  have hP : P * P = 0 := Matrix.single_mul_single_of_ne 1 j l j hlj 1
  have hPN : P * E[i, j] = 0 := Matrix.single_mul_single_of_ne 1 j l i hli 1
  have hNP : E[i, j] * P = E[i, l] := by
    change E[i, j] * E[j, l] = E[i, l]
    rw [Matrix.single_mul_single_same, one_mul]
  let f := traceZeroQuotientEntry433 (k := k) i j hij
  let g := traceZeroQuotientEntry433 (k := k) i l hli.symm
  have hfN : f (q E[i, j]) = 1 := Matrix.single_apply_same _ _ _
  have hfW : f (q E[i, l]) = 0 := by
    change E[i, l] i j = 0
    simp [Matrix.single, hlj]
  have hgN : g (q E[i, j]) = 0 := by
    change E[i, j] i l = 0
    simp [Matrix.single, hlj.symm]
  have hgW : g (q E[i, l]) = 1 := Matrix.single_apply_same _ _ _
  have hTest (t : k) : t ^ m * b = t * a := by
    let L := (1 : Mat) - t • P
    let R := (1 : Mat) + t • P
    have hRL : R * L = 1 := matrixSquareZeroTransvectionInverse433 P hP t
    have hLR : L * R = 1 := by
      simpa only [L, R, neg_smul, sub_eq_add_neg, neg_neg] using
        matrixSquareZeroTransvectionInverse433 P hP (-t)
    have hmat : L * E[i, j] * R = E[i, j] + t • E[i, l] := by
      change ((1 : Mat) - t • P) * E[i, j] * (1 + t • P) = _
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hPN, smul_zero, sub_zero,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hNP]
    have hvec : traceZeroFrameTraceMap433 L R hRL N = N + t • W := Subtype.ext hmat
    obtain ⟨c, hc⟩ := traceZeroEvenConjugateRootLine433 hn h₂ hm hcard τ hτ B hB L R hLR hRL i j hij
    change B (traceZeroFrameTraceMap433 L R hRL N) = c • q (L * E[i, j] * R) at hc
    rw [hvec, hmat, map_add, map_smulₛₗ, hτ, ha, hb, map_add, map_smul] at hc
    have hf := congrArg f hc
    have hfc : a = c := by
      simpa only [map_add, map_smul, hfN, hfW, smul_eq_mul, mul_one, mul_zero, add_zero] using hf
    have hg := congrArg g hc
    have hgc : t ^ m * b = c * t := by
      simpa only [map_add, map_smul, hgN, hgW, smul_eq_mul, mul_one, mul_zero, zero_add] using hg
    rw [hgc, ← hfc, mul_comm]
  have hab : b = a := by simpa only [one_pow, one_mul] using hTest 1
  obtain ⟨t, ht⟩ := finiteFieldExists_pow_ne_self433 hm (by omega : m < Fintype.card k)
  have htzero : (t ^ m - t) * a = 0 := by
    rw [sub_mul, sub_eq_zero, ← hab, hTest t, hab]
  have ha0 := (mul_eq_zero.mp htzero).resolve_left (sub_ne_zero.mpr ht)
  rw [ha, ha0, zero_smul]

#print axioms traceZeroQuotientEntry_apply433
#print axioms traceZeroEvenElementaryRootZero433

end LiftingAudit
