module

public import GlobalProof.NormalizeBrauer
public import Mathlib.FieldTheory.AbsoluteGaloisGroup

@[expose] public section


/-! The geometric group and the exact splitting statement needed
for scalar reciprocity. The factor set takes values in the algebraic
closure of the finite constants. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize

variable (k K : Type) [Field k] [Field K] [Algebra k K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

def geometric : Subgroup Γ where
  carrier := {g | ∀ x : Ω, IsAlgebraic k x → g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x hx
    change g (h x) = x
    rw [hh x hx,hg x hx]
  inv_mem' := by
    intro g hg x hx
    apply g.injective
    change g (g.symm x) = g x
    rw [g.apply_symm_apply,hg x hx]

def GeoSplit : Prop :=
  ∀ z : brauerCycles K Ω, (∀ g h, IsAlgebraic k (z.val g h).val) →
    ∃ b : geometric k K → Ωˣ, IsLocallyConstant b ∧
      (∀ g, IsSeparable K (b g).val) ∧
      ∀ g h : geometric k K,
        z.val g.val h.val = action K Ω g.val (b h) / b (g*h) * b g

#print axioms GeoSplit
end GlobalProof.FF.Brauer
end
