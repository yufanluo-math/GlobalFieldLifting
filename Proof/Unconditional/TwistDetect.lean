module

public import Unconditional.TwistTrace
public import Unconditional.TwistPrimitive
public import Unconditional.TwistSplit

@[expose] public section


/-!
# Detecting a dual one-cocycle

A global second cohomology class in the extension with prescribed
scalar localizations gives a compact class pairing against the dual
one-cocycle to the negative of the sum of those scalar traces.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxHeartbeats 2300000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 185000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ}
    {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsTopologicalGroup (L i)]
    (l : ∀ i, L i →* Q) (hl : ∀ i, Continuous (l i))
    {T B : Selmer.Action ℤ Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
    (cχ : Continuous χ) (e : FiniteDual T B χ j) (y : B.cycles)
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul ℤ T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
local notation "U" => unit cχ j
local notation "A" => extension cχ e y

attribute [local instance 2500] Submodule.module

theorem detect [Fintype V] {inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle}
    (w : Brauer.CupData l hl inv T B ht cχ e) (x : (A).H2)
    (u : ∀ i, (atLocal l hl (U) i).Z2)
    (hx : loc₂ l hl (A) x = Descent.localMap l hl (incl cχ e y)
      (fun i => (atLocal l hl (U) i).d1.range.mkQ (u i))) :
    ∃ t : compactH2 l hl T ht,
      w.pair t (B.cl y) = -(∑ i, inv i (fun g h => embed (p^j) ((u i).val g h))) := by
  obtain ⟨z,rfl⟩ := (A).d1.range.mkQ_surjective x
  choose b lb hb using fun i =>
    local_primitive (incl cχ e y) (l i) (hl i) z (u i) (congrFun hx i)
  exact local_trace l hl ht cχ e y w z u b lb hb

#check detect
#print axioms detect
end GlobalProof.FF.Twist
end
