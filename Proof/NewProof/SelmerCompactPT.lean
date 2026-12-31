module

public import NewProof.SelmerDualityLaw

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact duality on arbitrary finite Cartier dual pairs

Use the cochain cone of restriction with values in an arbitrary
discrete module and the transpose formula on all continuous local
one-cocycles. The only local terms in degrees one through three of
the cone are C⁰, C¹, C². Thus completing the local complex in negative
degrees does not alter this second cohomology.
-/
noncomputable section
namespace NewProof.Selmer.Standard
set_option maxRecDepth 7500
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 56000
variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (T D : Action R G)
open ContinuousRingLowDegree ContinuousCompactObstruction
variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] [Fintype V]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  (inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle)


variable [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : G × T.M => T.act x.1 x.2))

local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩

abbrev compactH2 := ConeClass.H2c R G T.M V L loc hloc T.act ht
abbrev compactZ1 (v : V) := Z1 R (L v) T.M (localAction R G T.M V L loc T.act v)
  (continuous_localAction R G T.M V L loc hloc T.act ht v)

def compactδ (z : ∀ v, compactZ1 loc hloc T ht v) : compactH2 loc hloc T ht :=
  localMap R G T.M V L loc hloc T.act ht (fun _ => ⊤) (fun v => ⟨z v,trivial⟩)

/-- The standard compact Poitou–Tate pairing with signs chosen so
that the transpose of the local map is positive. Multiplying the
whole pairing by minus one changes this convention. -/
structure CompactPT (e : FiniteDual T D ε j) where
  pair : compactH2 loc hloc T ht →+ D.H1 →+ RationalCircle
  balanced : ∀ (r : R) x y, pair (r • x) y = pair x (r • y)
  perfect : Function.Bijective pair.flip
  transpose : ∀ (z : ∀ v, compactZ1 loc hloc T ht v) (y : D.cycles),
    pair (compactδ loc hloc T ht z) (D.cl y) =
    ∑ v, inv v (fun g h => e.e.pair ((z v).val g) (D.act (loc v g) (y.val (loc v h))))

def CompactTheorem (R : Type) [CommRing R] (ε : G →* ℤ_[p]ˣ) : Prop :=
  ∀ (T D : Action R G) (j : ℕ) (e : FiniteDual T D ε j) [TopologicalSpace T.M]
    [DiscreteTopology T.M] (ht : Continuous (fun x : G × T.M => T.act x.1 x.2)),
      Nonempty (CompactPT loc hloc T D inv ht e)

#print axioms CompactPT
end NewProof.Selmer.Standard
