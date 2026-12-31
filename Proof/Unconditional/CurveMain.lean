module

public import Unconditional.DescentRight
public import GlobalProof.IntegralQuotient

@[expose] public section


/-!
# Theorem 1.1 over global function fields of characteristic different from p

The coefficient extension and the finite set of primes are existential.
There is no parity, semisimplicity, rank, determinant, or image condition.
The last theorem records compatible reductions on a single quotient.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix
open scoped MatrixGroups
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]

/-- All local and global duality inputs with the chosen comparison maps. -/
theorem duality_at_completions (hne : ringChar K ≠ p) :
    DualityAtCompletions F hne := by
  let c : Cross K p := ⟨function_char F,hne⟩
  let r := Classical.choice (Normalize.rootSequence c)
  have h := fromGlobal (actualModel F) r
    (Descent.compact_duality F c r) (euler_curve F c)
  exact h.arithmetic c F

variable {k : Type} [Field k] [Finite k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
    {n : ℕ} {ρ : Field.absoluteGaloisGroup K →* GL (Fin n) k}

include F in
/-- A continuous integral lift with finite ramification, in arbitrary rank. -/
theorem curve_1_1_unconditional (hne : ringChar K ≠ p) (hc : Continuous ρ) :
    Conclusion p ρ :=
  curve_1_1_progression F hne (Count.rosen913A F) (duality_at_completions F hne) hc

include F in
/-- The lift and all its truncations on the same ramification quotient. -/
theorem curve_1_1_compatible (hne : ringChar K ≠ p) (hc : Continuous ρ) :
    QuotientConclusion p ρ :=
  on_one_quotient (curve_1_1_unconditional F hne hc)

/-- The intrinsic formulation, with the function field presentation existential. -/
theorem theorem_1_1_cross_characteristic
    (hK : ∃ (F : Type) (_ : Field F) (_ : Finite F) (_ : Algebra (RatFunc F) K),
      FunctionField F K) (hne : ringChar K ≠ p) (hc : Continuous ρ) : Conclusion p ρ := by
  obtain ⟨F₀,_,_,_,_⟩ := hK
  exact curve_1_1_unconditional F₀ hne hc

#print axioms Count.rosen913A
#print axioms duality_at_completions
#print axioms curve_1_1_unconditional
#print axioms curve_1_1_compatible
#print axioms theorem_1_1_cross_characteristic
#check curve_1_1_unconditional
#check curve_1_1_compatible
#check theorem_1_1_cross_characteristic
end GlobalProof.FF
end
