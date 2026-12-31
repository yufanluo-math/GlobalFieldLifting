module

public import Unconditional.BrauerGlobal
public import GlobalProof.LimTheory

@[expose] public section


/-! Reciprocity for scalar global two-cocycles with finite support. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ValuativeRel
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {L : ∀ a : Point K, LocalModel a}
  {r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p


def Reciprocity (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop :=
  ∀ S : Finset (FinPrime K), S.Nonempty →
      ∀ (V : Type) [Fintype V] (a : V → Point K),
        Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
      ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (_hl : ∀ i, Continuous (l i)),
        (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
      ∀ (χ : (Y).group S →* ℤ_[p]ˣ) (cχ : Continuous χ), χ.comp ((Y).proj S) = ε →
      ∀ (j : ℕ) (z : (Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)).Z2),
        ∑ i, Normalize.trace L r (invariants L) (a i) (f i)
          (fun g h => embed (p^j) (z.val (l i g) (l i h))) = 0

#print axioms Reciprocity
end GlobalProof.FF.Brauer
end
