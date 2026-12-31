module

public import Unconditional.EulerCupOrder
public import Unconditional.GlobalLocal

@[expose] public section


/-!
# Perfectness from right nondegeneracy in both orders
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option maxRecDepth 15000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {Q V : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ} (cε : Continuous ε)
  (T B : Selmer.Action ℤ Q) (e : FiniteDual T B ε j)
  [TopologicalSpace T.M] [DiscreteTopology T.M] [TopologicalSpace B.M] [DiscreteTopology B.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
  (hb : Continuous (fun x : Q × B.M => B.act x.1 x.2))
attribute [local instance 2500] Submodule.module

attribute [local instance 3000] tupleOneGroup tupleTwoGroup

def imageEquality : Prop :=
  imageOrder (B:=T.H2) (Y:=Tuple₂ loc hc T) (loc₂ loc hc T) B.H0

theorem compact_perfect (et : GlobalLong.Euler T) (eb : GlobalLong.Euler B)
    (xt : imageEquality loc hc T B) (xb : imageEquality loc hc B T)
    (laws : ∀ i, LocalTate (L i) ℤ (ε.comp (loc i)) (inv i))
    (eul : ∀ i, AllEuler (L i) ℤ (p^j))
    (eq : Nat.card (Tuple₁ loc hc T) = Nat.card (Tuple₂ loc hc T) * Nat.card (Tuple₂ loc hc B))
    (x : Brauer.CupData loc hc inv T B ht cε e)
    (y : Brauer.CupData loc hc inv B T hb cε (swapDual e))
    (inx : Function.Injective x.pair.flip) (iny : Function.Injective y.pair.flip) :
    Function.Bijective x.pair.flip := by
  haveI := et.fin1
  haveI : Finite T.H2 := Nat.finite_of_card_ne_zero et.pos2.ne'
  haveI : Finite B.H2 := Nat.finite_of_card_ne_zero eb.pos2.ne'
  haveI : ∀ i, Finite (atLocal loc hc T i).H1 :=
    fun i => (eul i (atLocal loc hc T i) e.finiteT e.torsionT).fin1
  haveI : Finite (Tuple₁ loc hc T) := by unfold Tuple₁; infer_instance
  exact compact_bijective (A:=T.H1) (B:=T.H2) (C:=compactH2 loc hc T ht) (D:=B.H1)
    (E:=B.H2) (X:=Tuple₁ loc hc T) (Y:=Tuple₂ loc hc T) (Z:=Tuple₂ loc hc B)
    (U:=T.H0) (W:=B.H0) (loc₁ loc hc T) (loc₂ loc hc T) (loc₂ loc hc B)
    (compact_order loc hc T ht) (kernel_bound loc hc B hb y laws iny)
    et.balance eb.balance xt xb eq x.pair inx

#print axioms compact_perfect

end GlobalProof.FF.EulerGrowth
end
