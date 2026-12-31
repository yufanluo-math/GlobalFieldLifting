module

public import GlobalProof.FFScalarCup
public import GlobalProof.Scalar

@[expose] public section


/-!
# The arithmetic theorems for one finite module

We allow any enumeration of a nonempty finite set of primes, any
prolongation and any conjugate of the resulting local map. These are
the only presentations of compact cohomology used in either argument.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 110000

variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => Standard.continuous (Y) S f

abbrev Invariant (K : Type) [Field K] :=
  ∀ a : Point K, Gal(AlgebraicClosure K/K) →
    (D a → D a → RationalCircle) → RationalCircle

def fixed (ν : Invariant K) (v : FinPrime K) := ν (base v)

variable (p : ℕ) [Fact p.Prime] (ν : Invariant K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

/-- The same inputs as FFTheorems with the full trace in degree two. -/
structure Common (R : Type) [CommRing R] : Prop where
  finite : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Action R ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H1 ∧ Finite T.H2
  localEuler : ∀ (v : FinPrime K) (T : Action R (localGroup v)) (j : ℕ),
    Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  globalEuler : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Action R ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  tate : ∀ v g, LocalTate (localGroup v) R ((ε).comp ((Y).loc v)) (ν (base v) g)
  cup : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (V : Type) [Fintype V] (a : V → Point K),
      Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
    ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i)),
      (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
    ∀ χ : (Y).group S →* ℤ_[p]ˣ, χ.comp ((Y).proj S) = ε →
      CupTheorem l hl (fun i => ν (a i) (f i)) R χ
  compactThree : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (f : FinPrime K → Γ) (χ : (Y).group S →* ℤ_[p]ˣ), χ.comp ((Y).proj S) = ε →
    ∀ (T D : Action R ((Y).group S)) (j : ℕ), FiniteDual T D χ j →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
      Nonempty (compactH3 loc[S,f] hc[S,f] T ht ≃+ Char D.H0)
  high : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Action R ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)), FFH3Zero T ht

variable {p ν}
theorem Common.standard {R : Type} [CommRing R] (h : Common p ν R) :
    FFTheorems (Y) ε R (fixed ν) where
  finite := h.finite
  localEuler := h.localEuler
  globalEuler := h.globalEuler
  tate := h.tate
  compact S hn f χ hχ := toCompact _ _ _ (h.cup S hn S (fun i => base i.val)
    Subtype.val_injective (fun v => ⟨fun hv => ⟨⟨v,hv⟩,rfl⟩,by
      rintro ⟨i,rfl⟩
      exact i.property⟩) (fun i => f i.val) loc[S,f] hc[S,f] (fun _ _ => rfl) χ hχ)
  compactThree := h.compactThree
  high := h.high

#print axioms Common.standard
end GlobalProof.FF.Scalar
end
