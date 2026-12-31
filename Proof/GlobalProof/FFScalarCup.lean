module

public import GlobalProof.FFArInputs
public import NewProof.SelmerUnifiedDual
public import NewProof.SelmerUnifiedFill
public import NewProof.SelmerUnifiedTranspose
public import NewProof.SelmerUnifiedHigh

@[expose] public section


/-!
# One compact pairing for both applications of global duality

Lim, Theorem 4.2.6, in degree two against degree one. The trace is
specified on cochain representatives, using a primitive of the global
part of the cup product. Putting the global part equal to zero gives
the local transpose formula used in the Selmer calculation.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Standard
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxRecDepth 10500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
variable {R Q V : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V] {p j : ℕ} [Fact p.Prime]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
  (T D : Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
  {ε : Q →* ℤ_[p]ˣ} (e : FiniteDual T D ε j)
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht
local notation "cl₂" => ConeClass.cl R Q T.M V L loc hc T.act ht

structure CupPair where
  pair : compactH2 loc hc T ht →+ D.H1 →+ RationalCircle
  balanced : ∀ (s : R) x y, pair (s • x) y = pair x (s • y)
  perfect : Function.Bijective pair.flip
  trace : ∀ (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle),
    IsLocallyConstant (Function.uncurry a) →
    (∀ g h, p^j • a g h = 0) →
    (∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k))) →
    pair (cl₂ z) (D.cl y) =
      ∑ i, inv i (fun g h => a (loc i g) (loc i h) +
        e.e.pair (z.val.2 i g) (D.act (loc i g) (y.val (loc i h))))

def CupTheorem (R : Type) [CommRing R] (ε : Q →* ℤ_[p]ˣ) : Prop :=
  ∀ (T D : Action R Q) (j : ℕ) (e : FiniteDual T D ε j)
    [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)),
      Nonempty (CupPair loc hc inv T D ht e)

theorem toCompact (h : CupTheorem loc hc inv R ε) :
    CompactTheorem loc hc inv R ε := by
  intro T D j e _ _ ht
  obtain ⟨w⟩ := h T D j e ht
  refine ⟨w.pair,w.balanced,w.perfect,?_⟩
  intro z y
  let x := allowed R Q T.M V L loc hc T.act ht (fun _ => ⊤) (fun v => ⟨z v,trivial⟩)
  have d (g h k : Q) : cycloRep j (ε g) • (0 : RationalCircle) - 0 + 0 - 0 =
      e.e.pair (x.val.1 (g,h)) (D.act (g*h) (y.val k)) := by
    change _ = e.e.pair 0 _
    simp
  refine (w.trace x y 0 (IsLocallyConstant.const 0) (fun _ _ => smul_zero _) d).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (inv i)
  funext g h
  exact zero_add _

#print axioms toCompact
end GlobalProof.FF.Scalar
end
