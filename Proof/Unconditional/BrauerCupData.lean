module

public import GlobalProof.LimTheory

@[expose] public section


/-! A normalized trace and a pairing on compactly supported cohomology.
Perfectness is a separate assertion. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1120000
set_option synthInstance.maxHeartbeats 136000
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

structure CupData where
  tr : H3 loc hc U cu →+ RationalCircle
  local_sum : ∀ x : cycles loc hc U cu, x.val.1 = 0 →
    tr ((delta loc hc U cu).range.mkQ x) = ∑ i, inv i (fun g h => embed (p^j) (x.val.2 i (g,h)))
  pair : compactH2 loc hc T ht →+ D.H1 →+ RationalCircle
  cup : ∀ (z : Z) (y : D.cycles), pair (cl₂ z) (D.cl y) =
    tr ((delta loc hc U cu).range.mkQ (product cε e z y))

def CupData.toDuality (w : CupData loc hc inv T D ht cε e)
    (hp : Function.Bijective w.pair.flip) : Lim.Duality loc hc inv T D ht cε e where
  tr := w.tr
  local_sum := w.local_sum
  pair := w.pair
  perfect := hp
  cup := w.cup

#print axioms CupData.toDuality
end GlobalProof.FF.Brauer
end
