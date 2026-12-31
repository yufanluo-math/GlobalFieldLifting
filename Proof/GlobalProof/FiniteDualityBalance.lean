module

public import GlobalProof.FiniteDualityFill
public import NewProof.SelmerCompactProject

@[expose] public section


/-!
# Balance follows from the trace

For a scalar s the global cup of s z with y equals the global cup of
z with s y. Use the same primitive for both, and then identify the local
terms. Lim's additive pairing therefore needs no separate R-balance axiom.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open ValuativeRel
set_option maxRecDepth 11000
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

open NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}

open ContinuousRingLowDegree ContinuousCompactObstruction
variable {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
  (T D : Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
  (e : FiniteDual T D ε j)
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht
local notation "cl₂" => ConeClass.cl R Q T.M V L loc hc T.act ht
local notation "B" => boundary R Q T.M V L loc hc T.act ht

structure AdditiveCup where
  pair : compactH2 loc hc T ht →+ D.H1 →+ RationalCircle
  perfect : Function.Bijective pair.flip
  trace : ∀ (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle),
    IsLocallyConstant (Function.uncurry a) →
    (∀ g h, p^j • a g h = 0) →
    (∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k))) →
    pair (cl₂ z) (D.cl y) =
      ∑ i, inv i (fun g h => a (loc i g) (loc i h) +
        e.e.pair (z.val.2 i g) (D.act (loc i g) (y.val (loc i h))))

def AdditiveCups (R : Type) [CommRing R] (ε : Q →* ℤ_[p]ˣ) : Prop :=
  ∀ (T D : Action R Q) (j : ℕ) (e : FiniteDual T D ε j)
    [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)),
      Nonempty (AdditiveCup loc hc inv T D ht e)

theorem balance (w : AdditiveCup loc hc inv T D ht e) (cont : Continuous ε) (high : Vanish Q p)
    (s : R) (x : compactH2 loc hc T ht) (v : D.H1) :
    w.pair (s • x) v = w.pair x (s • v) := by
  obtain ⟨z,rfl⟩ := (B).range.mkQ_surjective x
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective v
  change w.pair (s • cl₂ z) (D.cl y) = w.pair (cl₂ z) (s • D.cl y)
  obtain ⟨a,ha,kill,d⟩ := primitive_cup e (globalTwo loc hc T ht (s • z)) y cont high
  have d' (g h k : Q) :
      cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
        e.e.pair (z.val.1 (g,h)) (D.act (g*h) ((s • y).val k)) := by
    rw [d]
    change e.e.pair (s • z.val.1 (g,h)) (D.act (g*h) (y.val k)) =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (s • y.val k))
    rw [map_smul (D.act (g*h)),e.e.balanced]
  rw [← map_smul,← map_smul,w.trace (s • z) y a ha kill d,w.trace z (s • y) a ha kill d']
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (inv i)
  funext g h
  apply congrArg (fun t => a (loc i g) (loc i h) + t)
  change e.e.pair (s • z.val.2 i g) (D.act (loc i g) (y.val (loc i h))) =
    e.e.pair (z.val.2 i g) (D.act (loc i g) (s • y.val (loc i h)))
  rw [map_smul (D.act (loc i g)),e.e.balanced]

theorem toCupTheorem (h : AdditiveCups loc hc inv R ε)
    (cont : Continuous ε) (high : Vanish Q p) : Scalar.CupTheorem loc hc inv R ε := by
  intro T D j e _ _ ht
  obtain ⟨w⟩ := h T D j e ht
  exact ⟨w.pair,balance loc hc inv T D ht e w cont high,w.perfect,w.trace⟩

#print axioms balance
#print axioms toCupTheorem
end GlobalProof.FF.Normalize
end
