module

public import Unconditional.BrauerFromGeo
public import Unconditional.FrobConstants

@[expose] public section


/-! A formal choice of the full constant field. The actual completions
remain the ones constructed from the original function-field model. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField
set_option Elab.async false
set_option maxHeartbeats 770000
set_option maxRecDepth 9000

theorem with_constants (k₀ K : Type) [Field k₀] [Finite k₀] [Field K]
    [Algebra (RatFunc k₀) K] [FunctionField k₀ K] {P : Prop}
    (h : ∀ (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K],
      algebraicClosure k K = ⊥ → P) : P := by
  let : Algebra k₀ K := ((algebraMap (RatFunc k₀) K).comp (algebraMap k₀ (RatFunc k₀))).toAlgebra
  let : IsScalarTower k₀ (RatFunc k₀) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField k₀ K := functionField_model k₀
  let k := algebraicClosure k₀ K
  let : Finite k := Module.finite_of_finite k₀
  let : IsFunctionField k K := Count.extend k₀
  exact h k (algebraicClosure.algebraicClosure_eq_bot k₀ K)

theorem full_constants {k K : Type} [Field k] [Field K] [Algebra k K]
    (hf : algebraicClosure k K = ⊥) (x : K) (hx : IsAlgebraic k x) :
    x ∈ Set.range (algebraMap k K) :=
  IntermediateField.mem_bot.mp (by rwa [← hf,mem_algebraicClosure_iff])

theorem model_reciprocity {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
    (geo : ∀ (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K],
      algebraicClosure k K = ⊥ → GeoSplit k K) : Reciprocity (actualModel k₀) r := by
  apply with_constants k₀ K
  intro k _ _ _ _ hf
  exact of_geometric c r k k₀ (full_constants hf) (geo k hf)

#print axioms model_reciprocity
end GlobalProof.FF.Brauer
end
