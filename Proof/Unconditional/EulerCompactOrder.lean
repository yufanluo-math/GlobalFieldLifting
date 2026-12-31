module

public import Unconditional.GlobalEuler
public import NewProof.SelmerCompactExact

@[expose] public section


/-!
# Order of the compact second cohomology group

The cochain maps give the exact sequence of local and compact
cohomology before invoking any duality theorem.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option maxRecDepth 15000
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {R Q V : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (T : Selmer.Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩


theorem compact_exact :
    ∃ δ : Tuple₁ loc hc T →+ compactH2 loc hc T ht,
      Function.Exact (loc₁ loc hc T) δ ∧
      Function.Exact δ (project loc hc T ht).toAddMonoidHom := by
  let c : LocalOne loc hc T ht →+ Tuple₁ loc hc T :=
    AddMonoidHom.mk' (classes loc hc T ht) (by
      intro x y
      funext i
      exact map_add (atLocal loc hc T i).cl (asLocal loc hc T ht i (x i))
        (asLocal loc hc T ht i (y i)))
  let d : LocalOne loc hc T ht →+ compactH2 loc hc T ht :=
    AddMonoidHom.mk' (compactδ loc hc T ht) (by
      intro x y
      exact map_add (NewProof.Selmer.localMap R Q T.M V L loc hc T.act ht (fun _ => ⊤))
        (fun i => ⟨x i,trivial⟩) (fun i => ⟨y i,trivial⟩))
  have onto : Function.Surjective c := classes_onto loc hc T ht
  obtain ⟨δ,hδ⟩ := through_quotient (X:=LocalOne loc hc T ht) (Y:=Tuple₁ loc hc T)
    (A:=compactH2 loc hc T ht) c onto d (fun x hx => by
    apply (δ_zero loc hc T ht x).mpr
    exact ⟨0,(map_zero _).trans hx.symm⟩)
  refine ⟨δ,?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    rw [hδ]
    exact δ_zero loc hc T ht x
  · intro z
    change project loc hc T ht z = 0 ↔ z ∈ Set.range δ
    rw [project_kernel]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨c x,hδ x⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,(hδ x).symm⟩

section General
variable {A X C B Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup C]
  [AddCommGroup B] [AddCommGroup Y]

def compactEquation (u : A →+ X) (w : B →+ Y) (U : Type) : Prop :=
  Nat.card U * Nat.card u.range = Nat.card X * Nat.card w.ker

theorem exact_equation (u : A →+ X) (v : C →+ B) (w : B →+ Y)
    (h : ∃ δ : X →+ C, Function.Exact u δ ∧ Function.Exact δ v) (h₃ : Function.Exact v w) :
    compactEquation u w C := by
  obtain ⟨δ,h₁,h₂⟩ := h
  unfold compactEquation
  rw [card_map δ,card_map v,ker_range h₁,ker_range h₂,ker_range h₃]
  ac_rfl
end General

attribute [local instance 2500] Submodule.module

local instance (priority := 3000) tupleOneGroup : AddCommGroup (Tuple₁ loc hc T) :=
  @Pi.addCommGroup V (fun i => (atLocal loc hc T i).H1) (fun _ => inferInstance)

local instance (priority := 3000) tupleTwoGroup : AddCommGroup (Tuple₂ loc hc T) :=
  @Pi.addCommGroup V (fun i => (atLocal loc hc T i).H2) (fun _ => inferInstance)

theorem project_additive : Function.Exact (project loc hc T ht).toAddMonoidHom
    (loc₂ loc hc T) := fun x => project_exact loc hc T ht x

theorem compact_order :
    compactEquation (A:=T.H1) (X:=Tuple₁ loc hc T) (B:=T.H2) (Y:=Tuple₂ loc hc T)
      (loc₁ loc hc T) (loc₂ loc hc T) (compactH2 loc hc T ht) :=
  exact_equation (A:=T.H1) (X:=Tuple₁ loc hc T) (C:=compactH2 loc hc T ht)
    (B:=T.H2) (Y:=Tuple₂ loc hc T) (loc₁ loc hc T) (project loc hc T ht).toAddMonoidHom
    (loc₂ loc hc T) (compact_exact loc hc T ht) (project_additive loc hc T ht)

#print axioms compact_order
end GlobalProof.FF.EulerGrowth
end
