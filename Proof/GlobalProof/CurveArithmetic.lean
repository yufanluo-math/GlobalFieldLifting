module

public import GlobalProof.Literature
public import GlobalProof.LocalClosureActual
public import GlobalProof.FiniteDuality
public import GlobalProof.LimInputs

@[expose] public section


/-!
# Theorem 1.1 in cross characteristic on the actual completions

Fix K, its presentation as a function field, and the coefficient
prime p. Every comparison is now constructed at the given prolongation.
The remaining arithmetic hypotheses concern finite abelian groups,
the local Brauer invariant and the finite Chebotarev theorem.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix
open scoped MatrixGroups
set_option maxRecDepth 12000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 220000
variable {K k : Type} [Field K] [Field k] [Finite k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

/-- One compatible system of roots and, for every prolongation, the
comparison with the completion at the underlying valuation ring. -/
def DualityAtCompletions
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) : Prop :=
  Lim.Arithmetic (actualModel (K:=K) F)
    (Classical.choice (Normalize.rootSequence (K:=K) (p:=p) ⟨function_char F,hne⟩))

theorem curve_1_1 [TopologicalSpace k] [DiscreteTopology k]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (cheb : Rosen913A K)
    (du : DualityAtCompletions F hne) (hc : Continuous ρ) : Conclusion p ρ := by
  have c : Cross K p := ⟨function_char F,hne⟩
  unfold DualityAtCompletions at du
  exact curve_lifting F hne cheb ((du.reduced c).standard c) hc

#print axioms curve_1_1
end GlobalProof.FF
end
