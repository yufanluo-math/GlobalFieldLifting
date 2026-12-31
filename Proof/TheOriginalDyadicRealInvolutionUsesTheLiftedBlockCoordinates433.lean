module

public import OriginalDyadicRealJordanBlocksLiftWithEveryAllowedDeterminant433
public import TheOriginalDyadicInvolutionHasItsPairAndFixedLineBasis433

@[expose] public section


noncomputable section
namespace LiftingAudit.NumberField

open Matrix Module LiftingRealInvolution

set_option Elab.async false
set_option maxHeartbeats 500000

private def blockBasisIndexes {m r u v : ℕ} (split : r = u + v) :
    ((Fin m ⊕ Fin r) ⊕ Fin m) ≃
      (Σ j : Fin m ⊕ (Fin u ⊕ Fin v), dyadicRealBlockCoordinate433 j) := by
  let fixed : Fin r ≃ Fin u ⊕ Fin v := (finCongr split).trans finSumFinEquiv.symm
  refine {
    toFun := fun z => match z with
      | .inl (.inl i) => ⟨.inl i, 0⟩
      | .inl (.inr j) => ⟨.inr (fixed j), 0⟩
      | .inr i => ⟨.inl i, 1⟩
    invFun := fun z => match z with
      | ⟨.inl i, j⟩ => Fin.cases (.inl (.inl i)) (fun _ => .inr i) j
      | ⟨.inr t, _⟩ => .inl (.inr (fixed.symm t))
    left_inv := ?_
    right_inv := ?_ }
  · rintro ((i | j) | i)
    · rfl
    · simp
    · rfl
  · rintro ⟨i | t, j⟩
    · fin_cases j <;> rfl
    · fin_cases j
      simp

/-- At every allowed determinant exponent, the literal matrix of the
original involution in a genuine basis is exactly the reduction of the
integral block lift. The indexing does not identify different old pairs. -/
theorem theOriginalDyadicRealInvolutionUsesTheLiftedBlockCoordinates433
    {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : Module.End k V) (sq : ∀ x, f (f x) = x) (b : ℕ)
    (lower : finrank k (LinearMap.range (f - LinearMap.id)) ≤ b)
    (upper : b ≤ finrank k V - finrank k (LinearMap.range (f - LinearMap.id))) :
    ∃ (m u v : ℕ) (basis : Basis (Σ j : Fin m ⊕ (Fin u ⊕ Fin v), dyadicRealBlockCoordinate433 j) k V),
      m = finrank k (LinearMap.range (f - LinearMap.id)) ∧ b = m + u ∧
      LinearMap.toMatrix basis basis f =
        Matrix.blockDiagonal' (fun j : Fin m ⊕ (Fin u ⊕ Fin v) =>
          match j with
          | .inl _ => jordanBlock k
          | .inr _ => (1 : Matrix (Fin 1) (Fin 1) k)) := by
  classical
  obtain ⟨m, r, old, rank, card, range, fixed, pair⟩ :=
    theOriginalDyadicInvolutionHasItsPairAndFixedLineBasis433 f sq
  obtain ⟨u, v, split, exponent⟩ :=
    admissibleRealNegativeCountSplitsFixedLines433 m r (finrank k V) b card
      (by rwa [rank]) (by rwa [rank])
  let idx := blockBasisIndexes (m := m) split
  let basis := old.reindex idx
  have zero (i : Fin m) : basis ⟨.inl i, 0⟩ = old (.inl (.inl i)) := by
    rw [Basis.reindex_apply]
    rfl
  have one (i : Fin m) : basis ⟨.inl i, 1⟩ = old (.inr i) := by
    rw [Basis.reindex_apply]
    rfl
  have onZero (i : Fin m) : f (basis ⟨.inl i, 0⟩) = basis ⟨.inl i, 0⟩ := by
    rw [zero, range]
  have onOne (i : Fin m) : f (basis ⟨.inl i, 1⟩) = basis ⟨.inl i, 0⟩ + basis ⟨.inl i, 1⟩ := by
    rw [zero, one, pair]
  have onFixed (i : Fin u ⊕ Fin v) (x : Fin 1) :
      f (basis ⟨.inr i, x⟩) = basis ⟨.inr i, x⟩ := by
    rw [Basis.reindex_apply]
    exact fixed (((finCongr split).trans finSumFinEquiv.symm).symm i)
  refine ⟨m, u, v, basis, rank, exponent, ?_⟩
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [LinearMap.toMatrix_apply]
  by_cases same : i = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq]
    rcases i with i | i
    · fin_cases x <;> fin_cases y <;>
        simp [onZero, onOne, jordanBlock, Basis.repr_self]
    · rw [onFixed]
      fin_cases x
      fin_cases y
      simp [Basis.repr_self]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ same]
    rcases j with j | j
    · fin_cases y <;> simp [onZero, onOne, Basis.repr_self, Ne.symm same]
    · rw [onFixed]
      simp [Basis.repr_self, Ne.symm same]

#print axioms theOriginalDyadicRealInvolutionUsesTheLiftedBlockCoordinates433

end LiftingAudit.NumberField
end
