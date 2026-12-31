module

public import GlobalProof.Cross
public import GlobalProof.Normalize

@[expose] public section


/-!
# The curve branch with the arithmetic statements on finite modules

The local Frobenius elements and a compatible family of tame generators
are consequences. No hypothesis supplies a lift of a representation.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix
open scoped MatrixGroups
set_option maxRecDepth 10000
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 220000
variable {K k : Type} [Field K] [Field k] [Finite k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

/-- The cross-characteristic case of Theorem 1.1 with the finite
Chebotarev theorem, local comparison and the finite-module theorems. -/
theorem curve_lifting [TopologicalSpace k] [DiscreteTopology k]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (cheb : Rosen913A K)
    (du : Normalize.Standard K p) (hc : Continuous ρ) : Conclusion p ρ := by
  have c : Cross K p := ⟨function_char F,hne⟩
  obtain ⟨M,ar⟩ := Normalize.Standard.frame F c du
  exact cross_characteristic F hne M cheb ar hc

#print axioms curve_lifting
end GlobalProof.FF
end
