module

public import NewProof.SelmerUnifiedPlaces
public import NewProof.SelmerUnifiedDigits
public import NewProof.SelmerBrauer
public import NewProof.SelmerCompactPT

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The compact-first cup product in ordinary scalar coordinates

In the shifted cone a compact cocycle (c,b) cups with η to give
(c ∪ η, b ∪ res η). Whenever da = c ∪ η, subtracting d(a,0)
leaves (0, res a + b ∪ res η). Each local value below is required
to be an actual multiplicative cocycle on the local absolute group.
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

open ContinuousRingLowDegree ContinuousCompactObstruction
open NewProof.Moving.Number
variable [Fintype I] [∀ i, IsTopologicalGroup (L i)]
  (ν : BrauerInvariant K)
  (loc : ∀ i, L i →* (places u l).group S) (hloc : ∀ i, Continuous (loc i))
  (P : Presentation u l S loc)
  (T D : Action R ((places u l).group S))
  [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : (places u l).group S × T.M => T.act x.1 x.2))
  {j : ℕ} {ε : (places u l).group S →* ℤ_[p]ˣ}
  (e : FiniteDual T D ε j) {ζ : Ω} (hz : IsPrimitiveRoot ζ (p^j))

local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "Q" => Places.group (places u l) S
local notation "Z" => CompactZ2 R (Places.group (places u l) S) T.M I L loc hloc T.act ht
local notation "cl₂" => ConeClass.cl R (Places.group (places u l) S) T.M I L loc hloc T.act ht


def unitAt {v : Place K} (a : Ω →ₐ[K] ClosureAt v) {m : ℕ} [NeZero m]
    {z : Ω} (h : IsPrimitiveRoot z m) (x : RationalCircle) : (ClosureAt v)ˣ :=
  (roots (h.map_of_injective a.injective) (digit m x)).toMul

omit [IsAlgClosure K Ω] in
lemma unitAt_embed {v : Place K} (a : Ω →ₐ[K] ClosureAt v) {m : ℕ} [NeZero m]
    {z : Ω} (h : IsPrimitiveRoot z m) (x : ZMod m) :
    unitAt a h (embed m x) = (roots (h.map_of_injective a.injective) x).toMul := by
  rw [unitAt,digit_embed]

omit [IsAlgClosure K Ω] in
lemma unitAt_coordinate (r : RootSequence Ω p) (v : Place K) (j : ℕ)
    {x : RationalCircle} (h : p^j • x = 0) :
    unitAt (embeddingAt u l v) (r.primitive j) x = encode u l r v x := by
  obtain ⟨a,rfl⟩ := embed_range h
  rw [unitAt_embed,encode_embed u l r v j]

structure Filling (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle) : Prop where
  lc : IsLocallyConstant (Function.uncurry a)
  torsion : ∀ g h, p^j • a g h = 0
  differential : ∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
    e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k))

def localValue (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle) (i : I) :
    TwoUnits (P.site i) :=
  fun g h => unitAt (P.embedding i) hz
    (a (loc i (P.equiv i g)) (loc i (P.equiv i h)) +
      e.e.pair (z.val.2 i (P.equiv i g))
        (D.act (loc i (P.equiv i g)) (y.val (loc i (P.equiv i h)))))

/-- Lim 4.2.6, compact-first order, degree two paired with degree one.
The formula uses the standard invariant on each Brauer group. -/
structure LimPair where
  pair : compactH2 loc hloc T ht →+ D.H1 →+ RationalCircle
  balanced : ∀ (s : R) x y, pair (s • x) y = pair x (s • y)
  perfect : Function.Bijective pair.flip
  trace : ∀ (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle),
    Filling u l loc hloc T D ht e z y a →
    (∀ i, localValue u l loc hloc P T D ht e hz z y a i ∈ brauerCycles (P.site i)) →
    pair (cl₂ z) (D.cl y) =
      ∑ i, ν (P.site i) (brauerRead (P.site i) (localValue u l loc hloc P T D ht e hz z y a i))

#print axioms LimPair
end NewProof.Selmer.Unified
