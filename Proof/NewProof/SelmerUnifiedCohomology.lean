module

public import NewProof.SelmerUnifiedCup
public import NewProof.SelmerCompactThird

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The common global duality hypotheses

The same finite-module statements give the compact theorem at
finite cyclic coefficients and on finite modules over the DVR.
The local index set may use any isomorphic presentations of the
actual local groups, with honest embeddings into their closures.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  {I : Type} {L : I → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
local notation "Y" => places u l

open Standard.Compact


structure Cohomology (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    (ν : BrauerInvariant K) : Prop where
  /-- Milne I.4.15. -/
  finite : ∀ S : Finset (Place K), ContainsRequired p S →
    ∀ (T : Action R ((Y).group S)) (j : ℕ),
      Finite T.M → (∀ x : T.M, p^j • x = 0) → Finite T.H1
  /-- Milne I.4.10(c), keeping real H³. -/
  high : ∀ S : Finset (Place K), ContainsRequired p S →
    ∀ (I : Type) [Fintype I] (L : I → Type) [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsTopologicalGroup (L i)] (loc : ∀ i, L i →* (Y).group S) (hloc : ∀ i, Continuous (loc i)),
    Presentation u l S loc → ∀ (T : Action R ((Y).group S)) (j : ℕ),
      Finite T.M → (∀ x : T.M, p^j • x = 0) →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
      H3Injective loc hloc T ht
  /-- Lim 4.2.6, degree two paired with degree one, using the
  compact-first product and the sum of local invariants. -/
  duality : ∀ S : Finset (Place K), ContainsRequired p S →
    ∀ (I : Type) [Fintype I] (L : I → Type) [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsTopologicalGroup (L i)] (loc : ∀ i, L i →* (Y).group S) (hloc : ∀ i, Continuous (loc i))
    (P : Presentation u l S loc) (χ : (Y).group S →* ℤ_[p]ˣ),
    χ.comp ((Y).proj S) = cyclotomic K Ω p →
    ∀ (T D : Action R ((Y).group S)) (j : ℕ) (e : FiniteDual T D χ j)
      [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2))
      (ζ : Ω) (hz : IsPrimitiveRoot ζ (p^j)),
      Nonempty (LimPair u l ν loc hloc P T D ht e hz)

#print axioms Cohomology
end NewProof.Selmer.Unified
