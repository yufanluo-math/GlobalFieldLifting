module

public import GlobalProof.LimProduct

@[expose] public section


/-!
# The trace formula from compact Poitou--Tate duality

The only evaluation rule required for the trace is the sum of the local
invariants on the image of the local H² groups. The global duality
hypothesis is perfectness of the compact cup followed by this trace.
The rule for all primitives is a consequence.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
  (T D : Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
variable (cε : Continuous ε) (e : FiniteDual T D ε j)
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht
local notation "cl₂" => ConeClass.cl R Q T.M V L loc hc T.act ht
local notation "U" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "cu" => Unified.primal_continuous (Unified.unitRep (p^j)) (ff_digits_lc cε j)

/-- Lim, Lemma 4.2.4 and Theorem 4.2.6 in degrees (2,1),
with the trace normalized by the last map of Poitou--Tate. -/
structure Duality where
  tr : H3 loc hc U cu →+ RationalCircle
  local_sum : ∀ x : cycles loc hc U cu, x.val.1 = 0 →
    tr ((delta loc hc U cu).range.mkQ x) = ∑ i, inv i (fun g h => embed (p^j) (x.val.2 i (g,h)))
  pair : compactH2 loc hc T ht →+ D.H1 →+ RationalCircle
  perfect : Function.Bijective pair.flip
  cup : ∀ (z : Z) (y : D.cycles), pair (cl₂ z) (D.cl y) =
    tr ((delta loc hc U cu).range.mkQ (product cε e z y))

def Duality.additive (w : Duality loc hc inv T D ht cε e) :
    AdditiveCup loc hc inv T D ht e where
  pair := w.pair
  perfect := w.perfect
  trace := by
    intro z y a ha kill d
    obtain ⟨x,hx,eq,eval⟩ := remove_global cε e z y a ha kill d
    rw [w.cup,eq,w.local_sum x hx]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (inv i)
    funext g h
    exact eval i g h

/-- Choosing two primitives changes neither the sum nor the class. -/
theorem primitive_independent (w : Duality loc hc inv T D ht cε e)
    (z : Z) (y : D.cycles) (a b : Q → Q → RationalCircle)
    (ha : IsLocallyConstant (Function.uncurry a)) (hb : IsLocallyConstant (Function.uncurry b))
    (ka : ∀ g h, p^j • a g h = 0) (kb : ∀ g h, p^j • b g h = 0)
    (da : ∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k)))
    (db : ∀ g h k, cycloRep j (ε g) • b h k - b (g*h) k + b g (h*k) - b g h =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k))) :
    ∑ i, inv i (fun g h => a (loc i g) (loc i h) + localCup e z y i g h) =
    ∑ i, inv i (fun g h => b (loc i g) (loc i h) + localCup e z y i g h) := by
  let q := Duality.additive loc hc inv T D ht cε e w
  exact (q.trace z y a ha ka da).symm.trans (q.trace z y b hb kb db)

#print axioms Duality.additive
#print axioms primitive_independent
end GlobalProof.FF.Lim
end
