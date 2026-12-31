module

public import TraceZeroOddRankTwoCoordinates433
public import TraceZeroOddRootTangentLinear433
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! The normal form for rank two in odd characteristic, obtained on
the actual scalar quotient from the cubic test on one root curve. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false
set_option quotPrecheck false

variable {k : Type*} [Field k] [Fintype k]

local notation "Mat" => Matrix (Fin 2) (Fin 2) k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k (Fin 2)
local notation "q" => Submodule.mkQ (traceZeroScalarLine k (Fin 2))

theorem traceZeroOddRankTwoLinearNormalForm433 (h₂ : (2 : k) ≠ 0) (hk : 5 ≤ Fintype.card k)
    (T : sl →ₗ[k] Q) (hT : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots (Fin 2) k →
      T X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) :
    ∃ W : Mat, ∃ a : k, ∀ X : sl, T X = q ((X : Mat) * W - W * (X : Mat) + a • (X : Mat)) := by
  obtain ⟨s, hs⟩ := (q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective (traceZeroScalarLine k (Fin 2))))
  let S := s.comp T
  have hLift (X : sl) : q (S X) = T X := LinearMap.ext_iff.mp hs (T X)
  have hTest (X : sl) (hX : (X : Mat) ∈ traceZeroMatrixRoots (Fin 2) k) :
      ((X : Mat) * S X).trace = 0 := by
    have h := (traceZeroRootTangentAnnihilator433 0 X (T X)).mp (hT X hX) X rfl
    rw [← hLift X] at h
    change (quotientScalarsEquivTraceDual 0 (Submodule.Quotient.mk (S X))) X = 0 at h
    rwa [quotientScalarsEquivTraceDual_apply] at h
  let A := S rankTwoTraceDiagonal433
  let B := S rankTwoTraceUpper433
  let C := S rankTwoTraceLower433
  let Δ : Mat → k := fun X => X 0 0 - X 1 1
  have hB : B 1 0 = 0 := by
    have h := hTest rankTwoTraceUpper433 (traceZeroElementaryMatrix_is_root433 0 1 (by decide))
    change (Matrix.single 0 1 1 * B).trace = 0 at h
    rwa [Matrix.trace_single_mul, one_smul] at h
  have hC : C 0 1 = 0 := by
    have h := hTest rankTwoTraceLower433 (traceZeroElementaryMatrix_is_root433 1 0 (by decide))
    change (Matrix.single 1 0 1 * C).trace = 0 at h
    rwa [Matrix.trace_single_mul, one_smul] at h
  have hPoly (t : k) :
      (Δ B + A 1 0) * t + (Δ A - C 1 0 - B 0 1) * t ^ 2 + (-Δ C - A 0 1) * t ^ 3 = 0 := by
    have h := hTest (rankTwoTraceCurve433 t) (rankTwoTraceCurve_root433 t)
    rw [rankTwoTraceCurve_pair433, rankTwoTraceCurve433, map_sub, map_add, map_smul, map_smul] at h
    change t * ((t * A 0 0 + B 0 0 - t ^ 2 * C 0 0) - (t * A 1 1 + B 1 1 - t ^ 2 * C 1 1)) +
      (t * A 1 0 + B 1 0 - t ^ 2 * C 1 0) - t ^ 2 * (t * A 0 1 + B 0 1 - t ^ 2 * C 0 1) = 0 at h
    rw [hB, hC] at h
    dsimp only [Δ]
    linear_combination h
  obtain ⟨h₁, h₂c, h₃⟩ := finiteFieldCubicCoefficientsZero433 (by omega) _ _ _ hPoly
  let a := Δ A / 2
  let W : Mat := !![0, -(Δ C / 2); Δ B / 2, B 0 1 - a]
  let G : sl →ₗ[k] Mat := ((LinearMap.mulRight k W - LinearMap.mulLeft k W).comp (sl).subtype) +
    a • (sl).subtype
  let L := (q).comp S
  let R := (q).comp G
  have hG (X : sl) : G X = (X : Mat) * W - W * (X : Mat) + a • (X : Mat) := rfl
  have hd : L rankTwoTraceDiagonal433 = R rankTwoTraceDiagonal433 := by
    change q A = q (G rankTwoTraceDiagonal433)
    rw [hG]
    apply rankTwoTraceQuotient_eq_of_coordinates433
    all_goals
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
    · change Δ A = (1 * 0 + 0 * (Δ B / 2) - (0 * 1 + (-(Δ C / 2)) * 0) + a * 1) -
        (0 * (-(Δ C / 2)) + (-1) * (B 0 1 - a) - (Δ B / 2 * 0 + (B 0 1 - a) * (-1)) + a * (-1))
      dsimp only [a]
      field_simp [h₂]
      ring
    · change A 0 1 = (1 * (-(Δ C / 2)) + 0 * (B 0 1 - a) - (0 * 0 + (-(Δ C / 2)) * (-1))) + a * 0
      field_simp [h₂]
      linear_combination -2 * h₃
    · change A 1 0 = (0 * 0 + (-1) * (Δ B / 2) - (Δ B / 2 * 1 + (B 0 1 - a) * 0)) + a * 0
      field_simp [h₂]
      linear_combination 2 * h₁
  have hu : L rankTwoTraceUpper433 = R rankTwoTraceUpper433 := by
    change q B = q (G rankTwoTraceUpper433)
    rw [hG]
    apply rankTwoTraceQuotient_eq_of_coordinates433
    all_goals
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
    · change Δ B = (0 * 0 + 1 * (Δ B / 2) - (0 * 0 + (-(Δ C / 2)) * 0) + a * 0) -
        (0 * (-(Δ C / 2)) + 0 * (B 0 1 - a) - (Δ B / 2 * 1 + (B 0 1 - a) * 0) + a * 0)
      field_simp [h₂]
      ring
    · change B 0 1 = (0 * (-(Δ C / 2)) + 1 * (B 0 1 - a) - (0 * 1 + (-(Δ C / 2)) * 0)) + a * 1
      ring
    · change B 1 0 = (0 * 0 + 0 * (Δ B / 2) - (Δ B / 2 * 0 + (B 0 1 - a) * 0)) + a * 0
      rw [hB]
      ring
  have hl : L rankTwoTraceLower433 = R rankTwoTraceLower433 := by
    change q C = q (G rankTwoTraceLower433)
    rw [hG]
    apply rankTwoTraceQuotient_eq_of_coordinates433
    all_goals
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
    · change Δ C = (0 * 0 + 0 * (Δ B / 2) - (0 * 0 + (-(Δ C / 2)) * 1) + a * 0) -
        (1 * (-(Δ C / 2)) + 0 * (B 0 1 - a) - (Δ B / 2 * 0 + (B 0 1 - a) * 0) + a * 0)
      field_simp [h₂]
      ring
    · change C 0 1 = (0 * (-(Δ C / 2)) + 0 * (B 0 1 - a) - (0 * 0 + (-(Δ C / 2)) * 0)) + a * 0
      rw [hC]
      ring
    · change C 1 0 = (1 * 0 + 0 * (Δ B / 2) - (Δ B / 2 * 0 + (B 0 1 - a) * 1)) + a * 1
      dsimp only [a]
      field_simp [h₂]
      linear_combination -2 * h₂c
  refine ⟨W, a, fun X => ?_⟩
  have heq : L X = R X := by
    rw [rankTwoTraceCoordinates433 X]
    simp only [map_add, map_smul, hd, hu, hl]
  exact (hLift X).symm.trans heq

#print axioms traceZeroOddRankTwoLinearNormalForm433

end LiftingAudit
