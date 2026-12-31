module

public import GlobalProof.FunctionField
public import Unconditional.BrauerFull
public import Unconditional.TsenGeoSplit

@[expose] public section


/-! The sum of local invariants for a global scalar two-cocycle,
using the actual completions, in arbitrary cross characteristic. -/
noncomputable section
namespace GlobalProof.FF
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 175000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem global_reciprocity (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (hne : ringChar K ≠ p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) :
    Brauer.Reciprocity (actualModel F) r :=
  Brauer.model_reciprocity ⟨function_char F,hne⟩ r F (fun k _ _ _ _ _ => Tsen.geoSplit k K)

#print axioms global_reciprocity
#check global_reciprocity
end GlobalProof.FF
end
