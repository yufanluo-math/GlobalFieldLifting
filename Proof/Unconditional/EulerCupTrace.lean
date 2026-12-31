module

public import Unconditional.BrauerCupData
public import NewProof.SelmerCompactSequence
public import NewProof.SelmerScalarTate
public import Unconditional.GlobalEuler

@[expose] public section


/-!
# The annihilation needed for the compact pairing

If a global degree-one class has zero restriction at every prime,
the compact pairing with the image of the local degree-one classes
vanishes. This uses the local trace and the formula for the cup,
without any global nondegeneracy assumption.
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

open GlobalProof.FF.Lim GlobalProof.FF.Normalize NewProof.Moving.Number
open ContinuousRingLowDegree ContinuousCompactObstruction

variable {R Q V : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (T : Selmer.Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩


variable [Fintype V] {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle}
  {D : Selmer.Action R Q} {cε : Continuous ε} {e : FiniteDual T D ε j}
  (w : Brauer.CupData loc hc inv T D ht cε e)

local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩

attribute [local instance 2500] Submodule.module

theorem cup_delta (z : LocalOne loc hc T ht) (y : D.cycles) :
    w.pair (compactδ loc hc T ht z) (D.cl y) =
      ∑ i, inv i (fun g h => e.e.pair ((z i).val g) (D.act (loc i g) (y.val (loc i h)))) := by
  let x := ContinuousCompactObstruction.allowed R Q T.M V L loc hc T.act ht
    (fun _ => ⊤) (fun i => ⟨z i,trivial⟩)
  have d (g h k : Q) : cycloRep j (ε g) • (0 : RationalCircle) - 0 + 0 - 0 =
      e.e.pair (x.val.1 (g,h)) (D.act (g*h) (y.val k)) := by
    change _ = e.e.pair 0 _
    simp
  obtain ⟨a,ha,eq,ev⟩ := remove_global cε e x y 0
    (IsLocallyConstant.const 0) (fun _ _ => smul_zero _) d
  refine (w.cup x y).trans ?_
  rw [eq,w.local_sum a ha]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (inv i)
  funext g h
  exact (ev i g h).trans (zero_add _)

theorem cup_vanish (laws : ∀ i, LocalTate (L i) R (ε.comp (loc i)) (inv i))
    (y : D.H1) (hy : loc₁ loc hc D y = 0)
    (x : compactH2 loc hc T ht) (hx : project loc hc T ht x = 0) :
    w.pair x y = 0 := by
  obtain ⟨z,rfl⟩ := (project_kernel loc hc T ht x).mp hx
  obtain ⟨b,rfl⟩ := D.d.range.mkQ_surjective y
  change w.pair _ (D.cl b) = _
  rw [cup_delta loc hc T ht w]
  apply Finset.sum_eq_zero
  intro i _
  let ei := localDual e (loc i) (hc i) (ε.comp (loc i)) rfl
  obtain ⟨t,_,he⟩ := (laws i).tate _ _ j ei
  have hz : (atLocal loc hc D i).cl (D.resZ (loc i) (hc i) b) = 0 := congrFun hy i
  exact (he (asLocal loc hc T ht i (z i)) (D.resZ (loc i) (hc i) b)).symm.trans
    (by rw [hz,map_zero])

#print axioms cup_delta
#print axioms cup_vanish

end GlobalProof.FF.EulerGrowth
end
