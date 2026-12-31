module

public import Unconditional.BrauerRootGlobal
public import Unconditional.BrauerReciprocity

@[expose] public section


/-! The scalar kernel requires only the following special case of
the Hasse norm theorem for constant-field extensions. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number
variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

def Hasse : Prop :=
  ∀ (m : ℕ) [NeZero m] (x : Kˣ),
    (∀ v : FinPrime K,
      embed m (((intrinsicPrime k v).ord x.val : ZMod m) * (intrinsicPrime k v).deg) = 0) →
    ∃ b : Γ → Ωˣ, IsLocallyConstant b ∧ (∀ g, IsSeparable K (b g).val) ∧
      ∀ g h, cyclicFactor k m x g h = action K Ω g (b h) / b (g*h) * b g

#print axioms Hasse
end GlobalProof.FF.Brauer
end
