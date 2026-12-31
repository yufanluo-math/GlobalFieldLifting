module

public import GlobalProof.FunctionField
public import GlobalProof.FFScalar
public import GlobalProof.Chebo

@[expose] public section


/-!
# A common duality input for moving ramification and stopping

The very same local invariant and compact trace are used in both
arguments. Neither finite-level representations nor any lifting
property for characteristic-zero representations occur in the inputs.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix
open scoped MatrixGroups
set_option maxRecDepth 10000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 210000
variable {K k : Type} [Field K] [Field k] [Finite k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

theorem Scalar.Arithmetic.selmerInput {M : Frame K} (h : Scalar.Arithmetic M p) :
    SelmerInput K p := by
  intro R _ _ _ _ _ _ _ _ _ _
  exact h.selmer R

theorem cross_characteristic [TopologicalSpace k] [DiscreteTopology k]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (M : Frame K) (cheb : Rosen913A K)
    (du : Scalar.Arithmetic M p) (hc : Continuous ρ) : Conclusion p ρ := by
  have c : Cross K p := ⟨function_char F,hne⟩
  exact function_field_lift F hne M (frobeniusClasses F cheb) (du.duality F c (transitive K)) du.selmerInput hc

#print axioms cross_characteristic
end GlobalProof.FF
end
