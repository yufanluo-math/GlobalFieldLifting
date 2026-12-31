module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section


open Matrix

namespace LiftingRealInvolution

/-- The nontrivial Jordan block for a real involution in characteristic two. -/
def jordanBlock (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 0, 1]

/-- An integral involution reducing to the nontrivial Jordan block. -/
def integralInvolution : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, -1]

theorem integralInvolution_sq : integralInvolution * integralInvolution = 1 := by decide

theorem integralInvolution_reduces :
    integralInvolution.map (Int.castRingHom (ZMod 2)) = jordanBlock (ZMod 2) := by decide

theorem jordanBlock_sq : jordanBlock (ZMod 2) * jordanBlock (ZMod 2) = 1 := by decide

/-- Any vector spanning an invariant line lies in the first coordinate line. -/
theorem eigenvector_second_eq_zero {k : Type*} [Field k] (v : Fin 2 → k) (a : k)
    (h : (jordanBlock k).mulVec v = a • v) : v 1 = 0 := by
  have h₀ : v 0 + v 1 = a * v 0 := by
    simpa [jordanBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h₁ : v 1 = a * v 1 := by
    simpa [jordanBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  by_contra hn
  have ha : a = 1 := mul_right_cancel₀ hn (by simpa using h₁.symm)
  exact hn (add_left_cancel (show v 0 + v 1 = v 0 + 0 by simpa [ha] using h₀))

/-- No choice of basis can express the residual block as a sum of invariant lines. -/
theorem jordanBlock_no_invariant_basis {k : Type*} [Field k]
    (M : Matrix (Fin 2) (Fin 2) k) (hdet : M.det ≠ 0) :
    ¬ ∀ j, ∃ a : k, (jordanBlock k).mulVec (fun i ↦ M i j) = a • (fun i ↦ M i j) := by
  intro hC
  have hrow (j : Fin 2) : M 1 j = 0 := by
    obtain ⟨a, ha⟩ := hC j
    exact eigenvector_second_eq_zero (fun i ↦ M i j) a ha
  apply hdet
  rw [Matrix.det_fin_two]
  simp only [hrow, mul_zero, sub_zero]

#print axioms integralInvolution_sq
#print axioms integralInvolution_reduces
#print axioms jordanBlock_sq
#print axioms eigenvector_second_eq_zero
#print axioms jordanBlock_no_invariant_basis

end LiftingRealInvolution
