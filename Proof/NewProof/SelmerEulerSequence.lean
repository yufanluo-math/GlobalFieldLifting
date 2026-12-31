module
public import Mathlib.Data.Fintype.BigOperators

public import NewProof.SelmerEulerCharacter
public import NewProof.SelmerEulerCycles
public import NewProof.SelmerDualityLaw

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The degree-one to degree-two part of the ordinary nine-term sequence

Local terms here are products over all places of the chosen support.
This file uses the exact sequence of Milne, Arithmetic Duality
Theorems, I, Theorem 4.10. Only the omitted arrows are existential.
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


abbrev Tuple₁ := ∀ v, (atLocal loc hloc T v).H1

def loc₁ : T.H1 →+ Tuple₁ loc hloc T :=
  AddMonoidHom.mk' (fun x v => res loc hloc T v x) (fun _ _ => funext fun _ => map_add _ _ _)

def allowed (Z : ∀ v, Submodule R (atLocal loc hloc T v).H1) :
    AddSubgroup (Tuple₁ loc hloc T) where
  carrier := {x | ∀ v, x v ∈ Z v}
  zero_mem' := fun v => (Z v).zero_mem
  add_mem' hx hy v := (Z v).add_mem (hx v) (hy v)
  neg_mem' hx v := (Z v).neg_mem (hx v)

variable [Fintype V] (t : LocalPairings loc hloc T D)

theorem card_allowed (Z : ∀ v, Submodule R (atLocal loc hloc T v).H1) :
    Nat.card (allowed loc hloc T Z) = ∏ v, Nat.card (Z v) := by
  let e : allowed loc hloc T Z ≃ (∀ v, Z v) := {
    toFun x v := ⟨x.val v,x.property v⟩
    invFun x := ⟨fun v => (x v).val,fun v => (x v).property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e,Nat.card_pi]

def sumCup : Tuple₁ loc hloc T →+ Char D.H1 :=
  AddMonoidHom.mk' (fun z => AddMonoidHom.mk'
    (fun y => ∑ v, (t v).pair (z v) (res loc hloc D v y))
    (fun _ _ => by simp only [map_add,Finset.sum_add_distrib])) (by
      intro x y
      apply AddMonoidHom.ext
      intro a
      change (∑ v, (t v).pair ((x+y) v) (res loc hloc D v a)) = _
      simp only [Pi.add_apply,map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib,
        AddMonoidHom.mk'_apply])

theorem orth_sum (Z : ∀ v, Submodule R (atLocal loc hloc T v).H1) (x : D.H1) :
    x ∈ selmer (P := fun v => (atLocal loc hloc D v).H1) (res loc hloc D)
      (fun v => perp (t v) (Z v)) ↔ ∀ y ∈ allowed loc hloc T Z, sumCup loc hloc T D t y x = 0 := by
  classical
  constructor
  · intro h y hy
    exact Finset.sum_eq_zero (fun v _ => h v (y v) (hy v))
  · intro h v z hz
    have hmem : Pi.single v z ∈ allowed loc hloc T Z := by
      intro w
      by_cases he : w = v
      · subst w
        rwa [Pi.single_eq_same]
      rw [Pi.single_eq_of_ne he]
      exact (Z w).zero_mem
    have a := h _ hmem
    change (∑ i, (t i).pair ((Pi.single v z : Tuple₁ loc hloc T) i) (res loc hloc D i x)) = 0 at a
    rw [Fintype.sum_eq_single v,Pi.single_eq_same] at a
    · exact a
    · intro w hw
      rw [Pi.single_eq_of_ne hw,map_zero,AddMonoidHom.zero_apply]

variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]

abbrev Tuple₂ := ∀ v, (atLocal loc hloc T v).H2

def loc₂ : T.H2 →+ Tuple₂ loc hloc T :=
  AddMonoidHom.mk' (fun x v => T.res2 (loc v) (hloc v) x)
    (fun _ _ => funext fun _ => map_add _ _ _)

def NineTerm : Prop :=
  ∃ (g : Char D.H1 →+ T.H2) (a : Tuple₂ loc hloc T →+ Char D.H0),
    Function.Exact (loc₁ loc hloc T) (sumCup loc hloc T D t) ∧
    Function.Exact (sumCup loc hloc T D t) g ∧
    Function.Exact g (loc₂ loc hloc T) ∧ Function.Exact (loc₂ loc hloc T) a ∧
    Function.Surjective a

set_option maxHeartbeats 850000 in
theorem order_before_euler [Finite D.M] [Finite D.H1] (pt : NineTerm loc hloc T D t)
    (Z : ∀ v, Submodule R (atLocal loc hloc T v).H1) :
    Nat.card (selmer (P := fun v => (atLocal loc hloc T v).H1) (res loc hloc T) Z) *
      Nat.card T.H2 * (∏ v, Nat.card (atLocal loc hloc T v).H1) * Nat.card D.H0 =
    Nat.card (selmer (P := fun v => (atLocal loc hloc D v).H1) (res loc hloc D)
      (fun v => perp (t v) (Z v))) *
      Nat.card T.H1 * (∏ v, Nat.card (atLocal loc hloc T v).H2) * (∏ v, Nat.card (Z v)) := by
  obtain ⟨g,a,fb,bg,gh,ha,onto⟩ := pt
  have h := LiftingAudit.FiniteSelmerExactCount.card_with_local_conditions
    (X₁ := T.H1) (Y₁ := Tuple₁ loc hloc T) (C₂ := Char D.H1) (X₂ := T.H2)
    (Y₂ := Tuple₂ loc hloc T) (C₃ := Char D.H0)
    (loc₁ loc hloc T) (sumCup loc hloc T D t) g (loc₂ loc hloc T) a (allowed loc hloc T Z) fb bg gh ha onto
  have eq := orthogonal_order (X := D.H1) (Y := Tuple₁ loc hloc T) (sumCup loc hloc T D t) (allowed loc hloc T Z)
    (selmer (P := fun v => (atLocal loc hloc D v).H1) (res loc hloc D)
      (fun v => perp (t v) (Z v))).toAddSubgroup (orth_sum loc hloc T D t Z)
  unfold LiftingAudit.FiniteSelmerExactCount.obstructionPart at h
  rw [eq,char_card,card_allowed] at h
  unfold Tuple₁ Tuple₂ at h
  rw [Nat.card_pi (β := fun v => (atLocal loc hloc T v).H1),
    Nat.card_pi (β := fun v => (atLocal loc hloc T v).H2)] at h
  exact h

#print axioms order_before_euler
end NewProof.Selmer.Standard
