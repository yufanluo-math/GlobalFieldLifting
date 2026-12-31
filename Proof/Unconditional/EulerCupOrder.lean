module

public import Unconditional.EulerCupKernel

@[expose] public section


/-!
# Counting the compact pairing

Let u denote localization in degree one for T, and let w and w'
denote localization in degree two for T and its dual. The inequality
#ker(u) ≤ #ker(w') is enough for full compact duality after the two
Euler formulas and the description of the localization images.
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


section Count
variable {A B C D E X Y Z : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {U W : Type} (u : A →+ X) (w : B →+ Y) (w' : E →+ Z)

def imageOrder (f : B →+ Y) (V : Type) : Prop :=
  Nat.card f.range * Nat.card V = Nat.card Y

omit [AddCommGroup C] [AddCommGroup D] in
theorem compact_card [Finite A] (hc : compactEquation u w C) (hk : kernelBound u w')
    (et : Nat.card A = Nat.card B * Nat.card U) (eb : Nat.card D = Nat.card E * Nat.card W)
    (xt : imageOrder w W) (xb : imageOrder w' U) (eq : Nat.card X = Nat.card Y * Nat.card Z) :
    Nat.card C ≤ Nat.card D := by
  unfold compactEquation at hc
  unfold kernelBound at hk
  unfold imageOrder at xt xb
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=A))
  calc
    Nat.card C * Nat.card A = Nat.card C * Nat.card u.range * Nat.card u.ker := by
      rw [card_map u,mul_comm (Nat.card u.ker),mul_assoc]
    _ = Nat.card X * Nat.card w.ker * Nat.card u.ker := by rw [hc]
    _ ≤ Nat.card X * Nat.card w.ker * Nat.card w'.ker := Nat.mul_le_mul_left _ hk
    _ = Nat.card D * Nat.card A := by
      rw [eq,← xt,← xb,et,eb,card_map w,card_map w']
      ac_rfl

theorem compact_bijective [Finite A] [Finite X] [Finite B] (hc : compactEquation u w C)
    (hk : kernelBound u w') (et : Nat.card A = Nat.card B * Nat.card U)
    (eb : Nat.card D = Nat.card E * Nat.card W)
    (xt : imageOrder w W) (xb : imageOrder w' U) (eq : Nat.card X = Nat.card Y * Nat.card Z)
    (t : C →+ Char D) (hi : Function.Injective t.flip) : Function.Bijective t.flip := by
  haveI : Finite C := by
    apply Nat.finite_of_card_ne_zero
    have pos : 0 < Nat.card X * Nat.card w.ker := Nat.mul_pos Nat.card_pos Nat.card_pos
    rw [← (show Nat.card C * Nat.card u.range = _ from hc)] at pos
    exact (Nat.pos_of_mul_pos_right pos).ne'
  haveI := char_finite C
  haveI := Finite.of_injective t.flip hi
  have le : Nat.card (Char C) ≤ Nat.card D := by
    rw [char_card]
    exact compact_card u w w' hc hk et eb xt xb eq
  haveI := Fintype.ofFinite D
  haveI := Fintype.ofFinite (Char C)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
  exact (Fintype.bijective_iff_injective_and_card t.flip).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective _ hi) le⟩

end Count
#print axioms compact_bijective

end GlobalProof.FF.EulerGrowth
end
