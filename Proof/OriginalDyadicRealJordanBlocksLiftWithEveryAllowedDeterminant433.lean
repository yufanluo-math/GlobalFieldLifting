module

public import DependentBlockDiagonalGL
public import RealInvolutionJordanBlock

@[expose] public section


noncomputable section
namespace LiftingAudit.NumberField

open LiftingCharZero.CHT LiftingRealInvolution Matrix
open scoped MatrixGroups

set_option Elab.async false
set_option maxHeartbeats 450000

/-- Label the size-two pairs, negative fixed lines, and positive fixed lines. -/
abbrev dyadicRealBlockCoordinate433 {m u v : ℕ} : Fin m ⊕ (Fin u ⊕ Fin v) → Type
  | .inl _ => Fin 2
  | .inr _ => Fin 1

instance {m u v : ℕ} (j : Fin m ⊕ (Fin u ⊕ Fin v)) :
    Fintype (dyadicRealBlockCoordinate433 j) := by cases j <;> infer_instance

instance {m u v : ℕ} (j : Fin m ⊕ (Fin u ⊕ Fin v)) :
    DecidableEq (dyadicRealBlockCoordinate433 j) := by cases j <;> infer_instance

private def pairUnit : GL (Fin 2) ℤ :=
  ⟨integralInvolution, integralInvolution, integralInvolution_sq, integralInvolution_sq⟩

private def integerBlocks (m u v : ℕ) :
    ∀ j : Fin m ⊕ (Fin u ⊕ Fin v), GL (dyadicRealBlockCoordinate433 j) ℤ
  | .inl _ => pairUnit
  | .inr (.inl _) => GeneralLinearGroup.scalar _ (-1)
  | .inr (.inr _) => 1

private theorem integerBlockSquare {m u v : ℕ} (j : Fin m ⊕ (Fin u ⊕ Fin v)) :
    integerBlocks m u v j * integerBlocks m u v j = 1 := by
  rcases j with _ | (_ | _)
  · exact Units.ext integralInvolution_sq
  · change GeneralLinearGroup.scalar (Fin 1) (-1) * GeneralLinearGroup.scalar (Fin 1) (-1) = _
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  · exact one_mul _

private theorem integerBlockDeterminant {m u v : ℕ} (j : Fin m ⊕ (Fin u ⊕ Fin v)) :
    GeneralLinearGroup.det (integerBlocks m u v j) =
      (Sum.elim (fun _ => (-1 : ℤˣ)) (Sum.elim (fun _ => -1) (fun _ => 1))) j := by
  rcases j with _ | (_ | _)
  · apply Units.ext
    change integralInvolution.det = (-1 : ℤ)
    decide
  · change GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) (-1)) = -1
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one]
  · exact map_one _

/-- Over any given coefficient ring with characteristic-two residue,
the original block matrices lift to an involution having determinant
`(-1)^(m+u)`. Each old pair contributes one minus sign. The `u` negative
and `v` positive fixed lines permit every number of minus signs from
`m` through `m+(u+v)`. -/
theorem originalDyadicRealJordanBlocksLiftWithEachAllowedDeterminant433
    {O k : Type*} [CommRing O] [Field k] [CharP k 2] (red : O →+* k)
    (m u v : ℕ) :
    ∃ A : GL (Σ j : Fin m ⊕ (Fin u ⊕ Fin v), dyadicRealBlockCoordinate433 j) O,
      A * A = 1 ∧ A.val.det = (-1 : O) ^ (m + u) ∧
      (GeneralLinearGroup.map red A).val =
        Matrix.blockDiagonal' (fun j : Fin m ⊕ (Fin u ⊕ Fin v) =>
          match j with
          | .inl _ => jordanBlock k
          | .inr _ => (1 : Matrix (Fin 1) (Fin 1) k)) := by
  let B := integerBlocks m u v
  let D := @dyadicRealBlockCoordinate433 m u v
  let A₀ := dependentBlockDiagonalGL D B
  let A := GeneralLinearGroup.map (Int.castRingHom O) A₀
  have square₀ : A₀ * A₀ = 1 := by
    change dependentBlockDiagonalGL D B * dependentBlockDiagonalGL D B = _
    have squareBlocks : B * B = 1 := funext integerBlockSquare
    rw [← map_mul, squareBlocks, map_one]
  have det₀ : A₀.val.det = (-1 : ℤ) ^ (m + u) := by
    have detUnit : GeneralLinearGroup.det A₀ = (-1 : ℤˣ) ^ (m + u) := by
      change GeneralLinearGroup.det (dependentBlockDiagonalGL D B) = _
      have entries : (fun j => GeneralLinearGroup.det (B j)) =
          Sum.elim (fun _ => (-1 : ℤˣ)) (Sum.elim (fun _ => -1) (fun _ => 1)) :=
        funext integerBlockDeterminant
      rw [dependentBlockDiagonalGL_det, entries, pow_add]
      simp [Fintype.prod_sum_type]
    have values := congrArg Units.val detUnit
    exact values
  refine ⟨A, ?_, ?_, ?_⟩
  · change GeneralLinearGroup.map (Int.castRingHom O) A₀ *
      GeneralLinearGroup.map (Int.castRingHom O) A₀ = 1
    rw [← map_mul, square₀, map_one]
  · change ((Int.castRingHom O).mapMatrix A₀.val).det = _
    rw [← RingHom.map_det, det₀, map_pow, map_neg, map_one]
  · have two : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have negOne : -(1 : k) = 1 :=
      neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two]; exact two)
    let φ := (red.comp (Int.castRingHom O))
    have cast : φ = Int.castRingHom k := RingHom.ext fun z => map_intCast red z
    change (A₀.val.map (Int.castRingHom O)).map red = _
    rw [Matrix.map_map, show (red ∘ Int.castRingHom O) = φ from rfl, cast]
    change (Matrix.blockDiagonal' (fun j => (B j).val)).map (Int.castRingHom k) = _
    rw [Matrix.blockDiagonal'_map _ _ (map_zero (Int.castRingHom k))]
    congr 1
    funext j
    rcases j with _ | (_ | _)
    · change integralInvolution.map (Int.castRingHom k) = jordanBlock k
      ext i j
      fin_cases i <;> fin_cases j <;> simp [integralInvolution, jordanBlock, negOne]
    · change (Matrix.scalar (Fin 1) (-1 : ℤ)).map (Int.castRingHom k) = 1
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.scalar, negOne]
    · exact Matrix.map_one (Int.castRingHom k) (map_zero _) (map_one _)

/-- The original interval of negative counts is exactly the interval
obtained by choosing which fixed lines carry a minus sign. -/
theorem admissibleRealNegativeCountSplitsFixedLines433
    (m r n b : ℕ) (rank : n = m + r + m) (lower : m ≤ b) (upper : b ≤ n - m) :
    ∃ u v : ℕ, r = u + v ∧ b = m + u := by
  refine ⟨b - m, r - (b - m), ?_, ?_⟩ <;> omega

#print axioms originalDyadicRealJordanBlocksLiftWithEachAllowedDeterminant433
#print axioms admissibleRealNegativeCountSplitsFixedLines433

end LiftingAudit.NumberField
end
