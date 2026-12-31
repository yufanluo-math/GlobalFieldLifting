module

public import Unconditional.EulerLower
public import Unconditional.GlobalFacts
public import Unconditional.BrauerGlobal

@[expose] public section


/-!
# Inputs for the function-field Euler argument

The compact cup product and a growth condition on degree-one cocycles
are stated separately. The normalization of the trace is fixed.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ValuativeRel
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {L : ∀ a : Point K, LocalModel a}
  {r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p


def GlobalCup (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop :=
  (∀ S : Finset (FinPrime K), S.Nonempty →
      ∀ (V : Type) [Fintype V] (a : V → Point K),
        Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
      ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i)),
        (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
      ∀ (χ : (Y).group S →* ℤ_[p]ˣ) (cχ : Continuous χ), χ.comp ((Y).proj S) = ε →
      ∀ (T B : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T B χ j),
        Eligible S T p → Eligible S B p → IsCartier r e ((Y).proj S) (MonoidHom.id Γ) →
      ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
        (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
        Nonempty (Duality l hl (fun i => trace L r (Brauer.invariants L) (a i) (f i)) T B ht cχ e))

def SlowTower (K : Type) [Field K] (p : ℕ) : Prop :=
  ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)) (j : ℕ),
      Finite T.M → (∀ x : T.M, p^j • x = 0) → Slow T p

#print axioms GlobalCup
#print axioms SlowTower
end GlobalProof.FF.EulerGrowth
end
