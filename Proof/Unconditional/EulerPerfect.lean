module

public import Unconditional.EulerPairing
public import Unconditional.EulerPlacePerfect

@[expose] public section


/-!
# From the two right injections to perfect compact duality

The proof is independent of the construction of the cup data. The
cardinality hypotheses concern the ordinary global Euler characteristic
and the images of the two localization maps in degree two.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  (L : ∀ a : Point K, LocalModel a)
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
  {V Q : Type} [Fintype V] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (a : V → Point K) (f : V → Gal(AlgebraicClosure K/K))
  (l : ∀ i, D (a i) →* Q) (hl : ∀ i, Continuous (l i))
  (χ : Q →* ℤ_[p]ˣ)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "invs" => fun i => Normalize.trace L r (Brauer.invariants L) (a i) (f i)


include c in
theorem perfect (cχ : Continuous χ)
    (hχ : ∀ i, χ.comp (l i) = (ε).comp (D (a i)).subtype)
    (T B : Selmer.Action ℤ Q) (j : ℕ) (e : FiniteDual T B χ j)
    [TopologicalSpace T.M] [DiscreteTopology T.M] [TopologicalSpace B.M] [DiscreteTopology B.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
    (hb : Continuous (fun x : Q × B.M => B.act x.1 x.2))
    (et : GlobalLong.Euler T) (eb : GlobalLong.Euler B)
    (xt : imageEquality l hl T B) (xb : imageEquality l hl B T)
    (x : Brauer.CupData l hl (invs) T B ht cχ e)
    (y : Brauer.CupData l hl (invs) B T hb cχ (swapDual e))
    (inx : Function.Injective x.pair.flip) (iny : Function.Injective y.pair.flip) :
    Function.Bijective x.pair.flip := by
  have laws (i : V) : LocalTate (D (a i)) ℤ (χ.comp (l i)) ((invs) i) := by
    rw [hχ i]
    exact Brauer.local_tate L r c (a i) (f i)
  exact compact_perfect l hl (invs) cχ T B e ht hb et eb xt xb laws
    (fun i => Brauer.local_euler L c (a i) j) (local_identity L r c a f l hl χ hχ e)
    x y inx iny

#print axioms perfect
#check perfect

end GlobalProof.FF.EulerGrowth
end
