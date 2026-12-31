module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! The scalar equations of the three-index roots give a common
diagonal coefficient. In characteristic three the two cycle sums
from the all-ones root supply the missing relation. -/

namespace LiftingAudit

set_option Elab.async false

variable {k I : Type*} [Field k]

theorem traceZeroTriangleCoefficientCoherence433 (b μ : I → I → k)
    (hPair : ∀ i j, i ≠ j → b i j + b j i = 2 * μ i j)
    (hTriangle : ∀ i j r, i ≠ j → i ≠ r → j ≠ r →
      b i j + b j r - b i r = μ i j)
    (hCycle : (3 : k) = 0 → ∀ i j r, i ≠ j → i ≠ r → j ≠ r →
      b i j + b j r + b r i = b j i + b r j + b i r)
    (i j r : I) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    μ i j = μ j r ∧ μ i j = μ i r ∧ μ i j = μ j i := by
  have hSym (x y z : I) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : μ x y = μ y x := by
    linear_combination hTriangle x y z hxy hxz hyz + hTriangle y x z hxy.symm hyz hxz -
      hPair x y hxy
  have hMid (x y z : I) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      μ x y + μ y z = 2 * μ x z := by
    linear_combination hPair x z hxz - hTriangle y x z hxy.symm hyz hxz -
      hTriangle y z x hyz hxy.symm hxz.symm + hSym x y z hxy hxz hyz
  have hone (x y z : I) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : μ x y = μ y z := by
    by_cases h₃ : (3 : k) = 0
    · linear_combination hTriangle z y x hyz.symm hxz.symm hxy.symm -
        hTriangle x y z hxy hxz hyz + hCycle h₃ x y z hxy hxz hyz -
        hSym y z x hyz hxy.symm hxz.symm
    · apply mul_left_cancel₀ h₃
      have h := hSym x y z hxy hxz hyz
      have h' := hSym y z x hyz hxy.symm hxz.symm
      linear_combination hMid z x y hxz.symm hyz.symm hxy -
        hMid y z x hyz hxy.symm hxz.symm + 2 * h - 2 * h'
  exact ⟨hone i j r hij hir hjr,
    (hone i j r hij hir hjr).trans
      ((hone j r i hjr hij.symm hir.symm).trans (hSym r i j hir.symm hjr.symm hij)), hSym i j r hij hir hjr⟩

#print axioms traceZeroTriangleCoefficientCoherence433

end LiftingAudit
