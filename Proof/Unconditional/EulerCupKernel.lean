module

public import Unconditional.EulerCupTrace
public import Unconditional.EulerCompactOrder

@[expose] public section


/-!
# Injection from a localization kernel into the character group of its dual kernel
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


section General
variable {A X C B Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup C]
  [AddCommGroup B] [AddCommGroup Y]

def kernelBound (u : A →+ X) (w : B →+ Y) : Prop :=
  Nat.card u.ker ≤ Nat.card w.ker

theorem bounds_of_annihilation [Finite B] (u : A →+ X) (v : C →+ B) (w : B →+ Y)
    (ex : Function.Exact v w) (pair : C →+ A →+ RationalCircle)
    (inj : Function.Injective pair.flip)
    (ann : ∀ x, u x = 0 → ∀ y, v y = 0 → pair y x = 0) : kernelBound u w := by
  have h (x : u.ker) : ∃ f : Char v.range, ∀ y, f (v.rangeRestrict y) = pair y x :=
    through_quotient v.rangeRestrict v.rangeRestrict_surjective (pair.flip x)
      (fun y hy => ann x x.property y (congrArg Subtype.val hy))
  choose f hf using h
  have hi : Function.Injective f := by
    intro x x' e
    apply Subtype.ext
    apply inj
    apply AddMonoidHom.ext
    intro y
    exact (hf x y).symm.trans ((DFunLike.congr_fun e _).trans (hf x' y))
  haveI := char_finite v.range
  unfold kernelBound
  rw [ker_range ex,← char_card v.range]
  exact Nat.card_le_card_of_injective f hi
end General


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


attribute [local instance 2500] Submodule.module
attribute [local instance 3000] tupleOneGroup tupleTwoGroup

theorem kernel_bound [Finite T.H2]
    (laws : ∀ i, LocalTate (L i) R (ε.comp (loc i)) (inv i))
    (inj : Function.Injective w.pair.flip) :
    kernelBound (A:=D.H1) (X:=Tuple₁ loc hc D) (B:=T.H2) (Y:=Tuple₂ loc hc T)
      (loc₁ loc hc D) (loc₂ loc hc T) :=
  bounds_of_annihilation (A:=D.H1) (X:=Tuple₁ loc hc D) (C:=compactH2 loc hc T ht)
    (B:=T.H2) (Y:=Tuple₂ loc hc T)
    (loc₁ loc hc D) (project loc hc T ht).toAddMonoidHom (loc₂ loc hc T)
    (project_additive loc hc T ht) w.pair inj (cup_vanish loc hc T ht w laws)

#print axioms kernel_bound

end GlobalProof.FF.EulerGrowth
end
