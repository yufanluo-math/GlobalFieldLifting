module

public import GlobalProof.Higher
public import GlobalProof.Quadratic
public import GlobalProof.Prolong

@[expose] public section


/-!
# Theorem 1.1 for a global function field of characteristic different from p

The finite constant field F need not be maximal. No separability of
K/F(t) is required. The only arithmetic inputs are local structure, the
qualitative Frobenius theorem and the finite-module duality statements.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix
open scoped MatrixGroups
set_option maxRecDepth 10500
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 230000
variable {K k : Type} [Field K] [Field k] [Finite k]
    {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

theorem function_char (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] :
    ringChar K ≠ 0 := by
  rw [← Algebra.ringChar_eq (RatFunc F) K,← Algebra.ringChar_eq F (RatFunc F)]
  exact CharP.ringChar_ne_zero_of_finite F

/-- The cross-characteristic conclusion, without an assumption on rank,
irreducibility, the residual image or the parity of the coefficient prime. -/
theorem function_field_lift [TopologicalSpace k] [DiscreteTopology k]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (hne : ringChar K ≠ p) (M : Frame K) (C : FrobeniusClasses K)
    (ar : DualityInput M (transitive K) p) (laws : SelmerInput K p)
    (hc : Continuous ρ) : Conclusion p ρ := by
  by_cases hn : n ≤ 1
  · exact one p F hn hc
  have c : Cross K p := ⟨function_char F, hne⟩
  have ha := (IsLocallyConstant.of_discrete (id : GL (Fin n) k → GL (Fin n) k)).comp_continuous hc
  obtain ⟨L,_,_,_,ι,E,_,_,_,_,q⟩ :=
    higher F c C ar (c.all_signs F) laws (by omega : 2 ≤ n) (ρ:=ρ) ha
  exact q.conclusion

#print axioms function_char
#print axioms function_field_lift
end GlobalProof.FF
end
