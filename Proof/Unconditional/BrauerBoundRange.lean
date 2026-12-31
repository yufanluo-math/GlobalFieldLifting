module

public import NewProof.SelmerEulerSequence
public import Unconditional.BrauerAnnCard

@[expose] public section


/-! Bound on a global image from the size of a character group. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer NewProof.Selmer.Standard
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 68000
attribute [local instance 2500] Submodule.module

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

section finite
variable {R V : Type} [CommRing R] [Fintype V] [Nonempty V]
    {G : V → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] (loc : ∀ i, G i →* Q) (hc : ∀ i, Continuous (loc i))
    (U D : NewProof.Selmer.Action R Q)

def bound {A B : Type} [AddCommGroup A] [AddCommGroup B] (w : A →+ B) (W : Type) : Prop :=
  Nat.card w.range * Nat.card W ≤ Nat.card B

def imageLimit : Prop :=
  bound (A:=U.H2) (B:=Tuple₂ loc hc U) (loc₂ loc hc U) D.H0

theorem bound_of_range {A : Type} [AddCommGroup A] {E : V → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Finite (E i)] {W : Type} [AddCommGroup W] (w : A →+ ∀ i, E i)
    (t : ∀ i, E i →+ W →+ RationalCircle)
    (hinj : ∀ i, Function.Injective (t i).flip)
    (hs : ∀ x y, ∑ i, t i (w x i) y = 0) :
    bound w W := by
  classical
  let i₀ : V := Classical.arbitrary V
  refine annihilator_bound i₀ t (hinj i₀) w.range ?_
  rintro _ ⟨x,rfl⟩ y
  exact hs x y

theorem imageLimit_of_sum (hfin : ∀ i, Finite (U.restrict (loc i) (hc i)).H2)
    (t : ∀ i, (U.restrict (loc i) (hc i)).H2 →+ D.H0 →+ RationalCircle)
    (hinj : ∀ i, Function.Injective (t i).flip)
    (hs : ∀ (z : U.Z2) (y : D.H0), ∑ i, t i (U.res2 (loc i) (hc i) (U.d1.range.mkQ z)) y = 0) :
    imageLimit loc hc U D := by
  classical
  letI := hfin
  have sum (x : U.H2) (y : D.H0) : ∑ i, t i (loc₂ loc hc U x i) y = 0 := by
    obtain ⟨z,rfl⟩ := U.d1.range.mkQ_surjective x
    exact hs z y
  unfold imageLimit
  have r := bound_of_range (V:=V) (A:=U.H2) (E:=fun i => (atLocal loc hc U i).H2)
    (W:=D.H0) (loc₂ loc hc U) t hinj sum
  exact r
end finite
#print axioms imageLimit_of_sum
end GlobalProof.FF.Brauer
end
