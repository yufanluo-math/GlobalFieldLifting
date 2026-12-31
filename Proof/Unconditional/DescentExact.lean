module

public import Unconditional.DescentCoker
public import Unconditional.ShapiroCurve

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
    {A B C : Selmer.Action ℤ Q} 

attribute [local instance 2500] Submodule.module

scoped instance (priority := 3000) tupleGroup (T : Selmer.Action ℤ Q) : AddCommGroup (Tuple₂ l hl T) :=
  @Pi.addCommGroup V (fun v => (atLocal l hl T v).H2) (fun _ => inferInstance)

abbrev Defect (T : Selmer.Action ℤ Q) := Coker (X:=T.H2) (X':=Tuple₂ l hl T) (loc₂ l hl T)

def localMap (i : A.Hom B) : Tuple₂ l hl A →+ Tuple₂ l hl B :=
  AddMonoidHom.mk' (fun (x : Tuple₂ l hl A) v => h2 (i.localize (l v) (hl v)) (x v)) (by
    intro x y
    exact funext fun v => map_add (h2 (i.localize (l v) (hl v))) (x v) (y v))

theorem square (i : A.Hom B) (x : A.H2) :
    localMap l hl i (loc₂ l hl A x) = loc₂ l hl B (h2 i x) := by
  obtain ⟨z,rfl⟩ := A.d1.range.mkQ_surjective x
  rfl

variable {i : A.Hom B} {r : B.Hom C} (ex : Selmer.Action.Exact i r)
omit [IsTopologicalGroup Q] in
include ex in
theorem local_exact : Function.Exact (localMap l hl i) (localMap l hl r) := by
  intro y
  constructor
  · intro h
    have hx (v) := (exact_h2 (ex.localize (l v) (hl v)) (y v)).mp (congrFun h v)
    exact ⟨fun v => (hx v).choose,funext fun v => (hx v).choose_spec⟩
  · rintro ⟨x,rfl⟩
    exact funext fun v => (exact_h2 (ex.localize (l v) (hl v)) _).mpr ⟨x v,rfl⟩

include ex in
theorem defect_bound [Finite (Tuple₂ l hl A)] [Finite (Tuple₂ l hl C)]
    (a : GlobalLong.Euler A) (b : GlobalLong.Euler B) (c : GlobalLong.Euler C) :
    Nat.card (Defect l hl B) ≤ Nat.card (Defect l hl A) * Nat.card (Defect l hl C) :=
  coker_bound (X:=A.H2) (Y:=B.H2) (Z:=C.H2) (X':=Tuple₂ l hl A)
    (Y':=Tuple₂ l hl B) (Z':=Tuple₂ l hl C)
    (loc₂ l hl A) (loc₂ l hl B) (loc₂ l hl C)
    (h2 i).toAddMonoidHom (h2 r).toAddMonoidHom (localMap l hl i) (localMap l hl r)
    (square l hl i) (square l hl r) (h2_surj ex a b c) (local_exact l hl ex)

variable [Finite V] {n : ℕ}

omit [IsTopologicalGroup Q] in
theorem finite_tuple (le : ∀ v, AllEuler (H v) ℤ n)
    (f : Finite A.M) (kill : ∀ x : A.M, n • x = 0) : Finite (Tuple₂ l hl A) := by
  haveI : ∀ v : V, Finite (atLocal l hl A v).H2 := fun v =>
    Nat.finite_of_card_ne_zero (le v _ f kill).pos2.ne'
  unfold Tuple₂
  infer_instance

omit [Finite V] in
theorem bound_iff' [Finite (Tuple₂ l hl A)] :
    Nat.card (Defect l hl A) ≤ n ↔ Nat.card (Tuple₂ l hl A) ≤ Nat.card (loc₂ l hl A).range * n :=
  bound_iff (X:=A.H2) (X':=Tuple₂ l hl A) (loc₂ l hl A)

#print axioms defect_bound
end GlobalProof.FF.Descent
end
