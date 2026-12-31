module

public import OriginalJordanDecompositionAction
public import JordanLengthGroupingShift
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section


noncomputable section
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 780000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped BigOperators DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A basis of the actual original residual vector space in which the
original nilpotent operator has the literal repeated Jordan shift
used in the arithmetic Frobenius calculation. -/
theorem exists_originalRepeatedJordanBasis (N : Module.End k V) (hN : IsNilpotent N) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (v : Module.Basis (Index m) k V),
      LinearMap.toMatrix v v N = shiftMatrix (m := m) 1 := by
  classical
  obtain ⟨d, hd⟩ := hN
  obtain ⟨b, len, e, he⟩ := nilpotent_original_module_decomposition_intertwines N hd
  let M : Fin b → Type _ := fun i => TruncatedPolynomialModule k (len i)
  let e₀ : V ≃ₗ[k] ⨁ i : Fin b, M i := (Module.AEval.of k V N).trans (e.restrictScalars k)
  let g := e₀.trans (DirectSum.linearEquivFunOnFintype k (Fin b) M)
  have hNg (x : V) (i : Fin b) :
      (show Truncated k (len i) from g (N x) i) =
        truncatedRoot k (len i) * (show Truncated k (len i) from g x i) := he x i
  let β (i : Fin b) : Module.Basis (Fin (len i)) k (M i) := truncatedMonomialBasis k (len i)
  let w := (Pi.basis β).map g.symm
  have hw : LinearMap.toMatrix w w N = Matrix.blockDiagonal' (fun i =>
      Algebra.leftMulMatrix (truncatedMonomialBasis k (len i)) (truncatedRoot k (len i))) := by
    ext x y
    rcases x with ⟨i,a⟩
    rcases y with ⟨j,c⟩
    rw [LinearMap.toMatrix_apply]
    change (Pi.basis β).repr (g (N (g.symm (Pi.basis β ⟨j,c⟩)))) ⟨i,a⟩ = _
    rw [Pi.basis_repr]
    let y : Truncated k (len i) := g (g.symm (Pi.basis β ⟨j,c⟩)) i
    have hh : (β i).repr (g (N (g.symm (Pi.basis β ⟨j,c⟩))) i) a =
        (truncatedMonomialBasis k (len i)).repr (truncatedRoot k (len i) * y) a :=
      congrArg (fun x : Truncated k (len i) => (truncatedMonomialBasis k (len i)).repr x a)
        (hNg (g.symm (Pi.basis β ⟨j,c⟩)) i)
    change (β i).repr (g (N (g.symm (Pi.basis β ⟨j,c⟩))) i) a = _
    have hy : y = Pi.single j (β j c) i := by
      dsimp only [y]
      rw [g.apply_symm_apply, Pi.basis_apply]
    rw [hh, hy]
    by_cases hij : i = j
    · subst j
      rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq]
      exact (Algebra.leftMulMatrix_eq_repr_mul _ _ _ _).symm
    · rw [Pi.single_eq_of_ne hij]
      change (truncatedMonomialBasis k (len i)).repr (truncatedRoot k (len i) * (0 : Truncated k (len i))) a = _
      rw [mul_zero, map_zero, Finsupp.zero_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  let n := Finset.univ.sup len
  have hlen (i : Fin b) : len i ≤ n := Finset.le_sup (Finset.mem_univ i)
  let h := jordanBlockLengthGrouping len hlen
  let v := w.reindex h
  refine ⟨n, jordanMultiplicity len, v, ?_⟩
  have hv : LinearMap.toMatrix v v N = Matrix.reindex h h (LinearMap.toMatrix w w N) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
    rw [show v = w.reindex h from rfl, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
  rw [hv, hw]
  exact jordanBlockLengthGrouping_shift k len hlen

#print axioms exists_originalRepeatedJordanBasis

end LiftingCharZero.TameJordan
