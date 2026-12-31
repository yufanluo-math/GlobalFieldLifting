module

public import Unconditional.BrauerBoundLocal
public import Unconditional.DescentExact
public import Unconditional.BrauerRestricted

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

open NewProof.Selmer.Standard.Compact

theorem count_from_char {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite Y] [Finite Z] (a : X →+ Y) (g : Z →+ Char Y)
    (hi : Function.Injective g) (van : ∀ x z, g z (a x) = 0)
    (sur : ∀ φ : Char Y, (∀ x, φ (a x) = 0) → ∃ z, ∀ w, φ w = g z w) :
    Nat.card a.range * Nat.card Z = Nat.card Y := by
  let π := QuotientAddGroup.mk' a.range
  let u (z : Z) : Char (Coker a) := QuotientAddGroup.lift a.range (g z) (by
    rintro _ ⟨x,rfl⟩
    exact van x z)
  have inj : Function.Injective u := fun _ _ he =>
    hi (AddMonoidHom.ext fun x => DFunLike.congr_fun he (π x))
  have onto : Function.Surjective u := by
    intro ψ
    obtain ⟨z,hz⟩ := sur (ψ.comp π) (fun x => by
      change ψ (π (a x)) = 0
      rw [show π (a x) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩,map_zero])
    refine ⟨z,AddMonoidHom.ext fun x => ?_⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective a.range x
    exact (hz y).symm
  rw [Nat.card_congr (Equiv.ofBijective u ⟨inj,onto⟩),char_card,mul_comm]
  exact a.range.card_eq_card_quotient_mul_card_addSubgroup.symm


variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
    {A B C : Selmer.Action ℤ Q} 

abbrev Invs (B : Selmer.Action ℤ Q) := ∀ v, (atLocal l hl B v).H0

scoped instance (priority := 3000) groupInvs (B : Selmer.Action ℤ Q) : AddCommGroup (Invs l hl B) :=
  @Pi.addCommGroup V (fun v => (atLocal l hl B v).H0) (fun _ => inferInstance)

def rest (B : Selmer.Action ℤ Q) : B.H0 →+ Invs l hl B :=
  AddMonoidHom.mk' (fun y v => Brauer.invRes (l v) (hl v) B y) (fun _ _ => rfl)

omit [IsTopologicalGroup Q] [∀ v, IsTopologicalGroup (H v)] in
theorem rest_inj (B : Selmer.Action ℤ Q) [Nonempty V] : Function.Injective (rest l hl B) := by
  let i := Classical.arbitrary V
  intro y z h
  exact Brauer.invRes_inj (l i) (hl i) B (congrFun h i)

structure Pair (T B : Selmer.Action ℤ Q) where
  t : Tuple₂ l hl T →+ Char (Invs l hl B)
  good : Function.Bijective t.flip
  zero : ∀ x z, t (loc₂ l hl T x) (rest l hl B z) = 0

variable {l hl}
def Diagonal (P : Pair l hl A B) : Prop :=
  ∀ y : Invs l hl B, (∀ x, P.t (loc₂ l hl A x) y = 0) → ∃ z, rest l hl B z = y

theorem diag_of_bound [Nonempty V] [Finite (Tuple₂ l hl A)] (P : Pair l hl A B)
    (h : Nat.card (Defect l hl A) ≤ Nat.card B.H0) : Diagonal P := by
  intro y hy
  have h' := dual_coker (X:=A.H2) (X':=Tuple₂ l hl A) (loc₂ l hl A) P.t
    (rest l hl B) (P.good.1.comp (rest_inj l hl B)) P.zero
  obtain ⟨z,hz⟩ := h'.2 h (P.t.flip y) hy
  exact ⟨z,P.good.1 (AddMonoidHom.ext fun x => (hz x).symm)⟩

theorem of_diagonal (P : Pair l hl A B) (d : Diagonal P) :
    ∀ φ : Char (Tuple₂ l hl A), (∀ x, φ (loc₂ l hl A x) = 0) →
      ∃ z, ∀ w, φ w = P.t w (rest l hl B z) := by
  intro φ h
  obtain ⟨y,rfl⟩ := P.good.2 φ
  obtain ⟨z,rfl⟩ := d y h
  exact ⟨z,fun _ => rfl⟩

theorem in_image (P : Pair l hl A B) (d : Diagonal P) (w : Tuple₂ l hl A)
    (h : ∀ z : B.H0, P.t w (rest l hl B z) = 0) : ∃ x, loc₂ l hl A x = w := by
  apply mem_range (X:=A.H2) (Y:=Tuple₂ l hl A) (loc₂ l hl A)
  intro φ hφ
  obtain ⟨z,hz⟩ := of_diagonal P d φ hφ
  exact (hz w).trans (h z)

theorem image_order [Nonempty V] [Finite (Tuple₂ l hl A)] [Finite B.M]
    (P : Pair l hl A B) (d : Diagonal P) :
    Nat.card (loc₂ l hl A).range * Nat.card B.H0 = Nat.card (Tuple₂ l hl A) :=
  count_from_char (X:=A.H2) (Y:=Tuple₂ l hl A) (loc₂ l hl A) (P.t.flip.comp (rest l hl B))
    (P.good.1.comp (rest_inj l hl B)) P.zero (of_diagonal P d)

#print axioms diag_of_bound
#print axioms in_image
#print axioms image_order
end GlobalProof.FF.Descent
end
