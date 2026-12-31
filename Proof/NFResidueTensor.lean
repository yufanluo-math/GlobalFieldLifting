module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section


/-! The entrywise reduction identity implies the isomorphism of representations
in the definition of a lift. The intertwiner preserves the specified basis. -/

noncomputable section
namespace NumberFieldConclusion
open Matrix
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false

variable {k l : Type*} [Field k] [Field l] {I : Type*} [Fintype I] [DecidableEq I]

/-- The standard coordinate equivalence after scalar extension intertwines
a matrix and its scalar extension. -/
theorem tensorCoordinates_intertwine [Algebra k l] (M : Matrix I I k) (N : Matrix I I l)
    (h : ∀ a b, N a b = algebraMap k l (M a b)) (z : l ⊗[k] (I → k)) :
    TensorProduct.piScalarRight k l l I ((Matrix.toLin' M).baseChange l z) =
      Matrix.toLin' N (TensorProduct.piScalarRight k l l I z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul t v =>
    funext a
    simp only [LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, mul_assoc, h]

/-- Reduction of a lift is isomorphic, as a representation of the original
group, to the scalar extension along the specified residue embedding. -/
theorem residueTensorEquiv {G R : Type*} [Group G] [CommRing R] (i : k →+* l) (r : R →+* l)
    (bar : G →* GL I k) (ρ : G →* GL I R)
    (red : ∀ g a b, r ((ρ g).val a b) = i ((bar g).val a b)) :
    letI : Algebra k l := i.toAlgebra
    ∃ e : (l ⊗[k] (I → k)) ≃ₗ[l] (I → l),
      (∀ t v a, e (t ⊗ₜ[k] v) a = i (v a) * t) ∧
      ∀ g z, e ((Matrix.toLin' (bar g).val).baseChange l z) =
        Matrix.toLin' (GeneralLinearGroup.map r (ρ g)).val (e z) := by
  let : Algebra k l := i.toAlgebra
  refine ⟨TensorProduct.piScalarRight k l l I, ?_, ?_⟩
  · intro t v a
    rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    exact Algebra.smul_def (v a) t
  · intro g z
    exact tensorCoordinates_intertwine _ _ (red g) z

#print axioms tensorCoordinates_intertwine
#print axioms residueTensorEquiv
end NumberFieldConclusion
end
