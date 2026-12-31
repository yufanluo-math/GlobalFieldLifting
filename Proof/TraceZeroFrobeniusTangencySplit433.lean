module

public import FiniteFieldFrobeniusSemilinearSplit433
public import FiniteFieldFrobeniusCoefficientMem433
public import TraceZeroRootAdditiveSpan433
public import TraceZeroScalarBracketCentralizer433
public import Mathlib.Algebra.Algebra.RestrictScalars

@[expose] public section


/-! The Frobenius pieces of a root-tangent map are individually tangent
to each of the literal rank-one square-zero root matrices. -/

noncomputable section

namespace LiftingAudit

open Matrix FiniteField

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000

variable {F k I : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "D" => Fin (Module.finrank F k)
local notation "σ" i:max => (frobeniusAlgHom F k ^ (Fin.val i)).toRingHom
local notation "U" => RestrictScalars F k sl
local notation "V" => RestrictScalars F k Q

attribute [local instance] RestrictScalars.moduleOrig

private def restrictScalarsOriginal433 (F k M : Type*) [Field F] [Field k]
    [Algebra F k] [AddCommGroup M] [Module k M] : RestrictScalars F k M ≃ₗ[k] M where
  toAddEquiv := RestrictScalars.addEquiv F k M
  map_smul' := fun _ _ => rfl

local notation "eU" => restrictScalarsOriginal433 F k sl
local notation "eV" => restrictScalarsOriginal433 F k Q

omit [Finite k] in
private theorem rootSpan_nonzero_smul433 (X : Mat) (hX : X ∈ traceZeroMatrixRoots I k)
    {a : k} (ha : a ≠ 0) : a • X ∈ traceZeroMatrixRoots I k := by
  obtain ⟨htr, hr, hsq⟩ := hX
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_smul, htr, smul_zero]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors X (mem_nonZeroDivisors_of_ne_zero ha), hr]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero, smul_zero]

omit [Finite k] in
private theorem traceZeroScalarQuotientBracket_smul_left433 (a : k) (X : Mat) (qA : Q) :
    traceZeroScalarQuotientBracket (a • X) qA = a • traceZeroScalarQuotientBracket X qA := by
  obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (traceZeroScalarLine k I) qA
  let q := (traceZeroScalarLine k I).mkQ
  change q ((a • X) * A - A * (a • X)) = a • q (X * A - A * X)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul]

theorem traceZeroFrobeniusTangencySplit433
    (T : U →ₗ[F] V)
    (ht : ∀ N : U, ((eU) N : Mat) ∈ traceZeroMatrixRoots I k →
      (eV) (T N) ∈ (traceZeroScalarQuotientBracket ((eU) N : Mat)).range) :
    ∃ b : (i : D) → U →ₛₗ[(σ i)] V,
      (∀ X : U, T X = ∑ i, b i X) ∧
      ∀ (N : U) (_ : ((eU) N : Mat) ∈ traceZeroMatrixRoots I k) (i : D),
        (eV) (b i N) ∈ (traceZeroScalarQuotientBracket ((eU) N : Mat)).range := by
  let a := (Module.finBasis k sl).map (eU).symm
  let c := (Module.finBasis k Q).map (eV).symm
  let b : (i : D) → U →ₛₗ[(σ i)] V :=
    @finiteFieldFrobeniusSemilinearPiece433 F k U V _ _
      _ _ _ _ _
      _ (RestrictScalars.module F k sl) (RestrictScalars.moduleOrig F k sl)
      (RestrictScalars.isScalarTower F k sl)
      _ (RestrictScalars.module F k Q) (RestrictScalars.moduleOrig F k Q)
      (RestrictScalars.isScalarTower F k Q) _ _ a c T
  have hs (X : U) : T X = ∑ i, b i X :=
    @finiteFieldFrobeniusSemilinearSplit433 F k U V _ _
      _ _ _ _ _
      _ (RestrictScalars.module F k sl) (RestrictScalars.moduleOrig F k sl)
      (RestrictScalars.isScalarTower F k sl)
      _ (RestrictScalars.module F k Q) (RestrictScalars.moduleOrig F k Q)
      (RestrictScalars.isScalarTower F k Q) _ _ a c T X
  refine ⟨b, hs, ?_⟩
  intro N hN
  apply finiteFieldFrobenius_coeff_mem433 F
    (traceZeroScalarQuotientBracket ((eU) N : Mat)).range (fun i => (eV) (b i N))
  intro x
  have hsum : (∑ i, x ^ (Fintype.card F ^ i.val) • (eV) (b i N)) = (eV) (T (x • N)) := by
    rw [hs, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ, map_smul, finiteFieldFrobeniusRing_apply433]
  rw [hsum]
  by_cases hx : x = 0
  · rw [hx, zero_smul, map_zero, map_zero]
    exact Submodule.zero_mem _
  · have hxN : ((eU) (x • N) : Mat) ∈ traceZeroMatrixRoots I k := by
      rw [map_smul]
      exact rootSpan_nonzero_smul433 ((eU) N : Mat) hN hx
    obtain ⟨A, hA⟩ := ht (x • N) hxN
    refine ⟨x • A, ?_⟩
    rw [map_smul, ← traceZeroScalarQuotientBracket_smul_left433]
    simpa only [map_smul, Submodule.coe_smul] using hA

#print axioms traceZeroFrobeniusTangencySplit433

end LiftingAudit
