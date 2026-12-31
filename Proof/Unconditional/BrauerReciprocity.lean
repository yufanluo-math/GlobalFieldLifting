module

public import Unconditional.BrauerConstantSymbol
public import Unconditional.BrauerWeighted

@[expose] public section


/-! Reciprocity for the classes of cyclic algebras coming from
constant extensions. This statement uses the same local invariants
as the lifting argument. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Moving.Number NewProof.Selmer Normalize
set_option maxRecDepth 13000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000

variable (k : Type) [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
    (m : ℕ) [NeZero m] (k₀ : Type) [Field k₀] [Finite k₀]
    [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "A" a => actualModel k₀ a

def symbol (x : Kˣ) (a : Point K) (σ : Γ) : RationalCircle :=
  inv (A a).F (A a).E (brauerRead (A a).F (A a).E (localFactor k m k₀ a x σ))

theorem symbol_eval (x : Kˣ) (a : Point K) (σ : Γ) :
    symbol k m k₀ x a σ =
      embed m (((intrinsicPrime k a.v).ord x.val : ZMod m) * (intrinsicPrime k a.v).deg) :=
  localFactor_invariant k m k₀ a x σ

theorem reciprocity (x : Kˣ) {V : Type} [Fintype V] (a : V → Point K)
    (hi : Function.Injective (fun i => (a i).v)) (σ : V → Γ)
    (cut : ∀ v : FinPrime K, v ∉ Set.range (fun i => (a i).v) →
      symbol k m k₀ x (base v) 1 = 0) :
    ∑ i, symbol k m k₀ x (a i) (σ i) = 0 := by
  let u := placesEquiv k K
  let v := fun i => (a i).v
  simp only [symbol_eval]
  refine weighted_sum (u ∘ v) (u.injective.comp hi) x.val m ?_
  intro w hw
  obtain ⟨b,rfl⟩ := u.surjective w
  have hb : b ∉ Set.range v := by
    rintro ⟨i,rfl⟩
    exact hw ⟨i,rfl⟩
  exact (symbol_eval k m k₀ x (base b) 1).symm.trans (cut b hb)

#print axioms reciprocity
end GlobalProof.FF.Brauer
end
