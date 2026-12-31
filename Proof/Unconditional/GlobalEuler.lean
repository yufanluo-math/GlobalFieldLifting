module

public import Unconditional.GlobalConnecting

@[expose] public section


/-!
# The Euler identity implies right exactness of second cohomology

This argument only uses the Euler identity for the three members of
the given short exact sequence. It uses no cohomological dimension bound.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer LiftingAudit.FiniteSelmerExactCount
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

section Count
variable {U V W X Y Z : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

theorem ker_range {a : U →+ V} {b : V →+ W} (h : Function.Exact a b) :
    b.ker = a.range := by
  ext v
  exact h v

theorem card_inj (a : U →+ V) (ha : Function.Injective a) :
    Nat.card U = Nat.card a.range := by
  rw [card_map a,AddSubgroup.card_eq_one.mpr (a.ker_eq_bot ha),one_mul]

theorem card_exact (a : U →+ V) (b : V →+ W)
    (ha : Function.Injective a) (hb : Function.Surjective b) (e : Function.Exact a b) :
    Nat.card V = Nat.card U * Nat.card W := by
  rw [card_map b,ker_range e,← card_inj a ha,AddMonoidHom.range_eq_top.mpr hb,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv]

theorem card_segment (a : U →+ V) (b : V →+ W) (c : W →+ X) (d : X →+ Y) (e : Y →+ Z)
    (ha : Function.Injective a) (hab : Function.Exact a b) (hbc : Function.Exact b c)
    (hcd : Function.Exact c d) (hde : Function.Exact d e) :
    Nat.card U * Nat.card W * Nat.card Y =
      Nat.card V * Nat.card X * Nat.card e.range := by
  have b' := card_map b
  have c' := card_map c
  have d' := card_map d
  have e' := card_map e
  rw [ker_range hab] at b'
  rw [ker_range hbc] at c'
  rw [ker_range hcd] at d'
  rw [ker_range hde] at e'
  rw [b',c',d',e',card_inj a ha]
  ring
end Count

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Action R G} {i : A.Hom B} {r : B.Hom C} (h : Action.Exact i r)

structure Euler (T : Action R G) : Prop where
  fin : Finite T.M
  fin1 : Finite T.H1
  balance : Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0

theorem Euler.pos2 (e : Euler A) : 0 < Nat.card A.H2 := by
  haveI := e.fin1
  have a : 0 < Nat.card A.H1 := Nat.card_pos
  rw [e.balance] at a
  exact Nat.pos_of_mul_pos_right a

theorem Euler.card (e : Euler A) :
    Nat.card A.cycles = Nat.card A.H2 * Nat.card A.M := by
  haveI := e.fin
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card A.H0 from Nat.card_pos)
  rw [← A.card_H1,e.balance]
  ring

theorem Euler.posZ (e : Euler A) : 0 < Nat.card A.cycles := by
  haveI := e.fin
  rw [e.card]
  exact Nat.mul_pos e.pos2 Nat.card_pos

include h

theorem card_H2_range :
    Nat.card A.cycles * Nat.card C.cycles * Nat.card B.H2 =
      Nat.card B.cycles * Nat.card A.H2 * Nat.card (h2 r).toAddMonoidHom.range :=
  card_segment i.z.toAddMonoidHom r.z.toAddMonoidHom (connecting h).toAddMonoidHom
    (h2 i).toAddMonoidHom (h2 r).toAddMonoidHom (i.z_injective h.inj)
    h.exact_z (exact_z_connecting h) (exact_connecting_h2 h) (exact_h2 h)

theorem h2_surj (a : Euler A) (b : Euler B) (c : Euler C) :
    Function.Surjective (h2 r) := by
  haveI : Finite C.H2 := Nat.finite_of_card_ne_zero c.pos2.ne'
  have hm := card_exact i.map.toAddMonoidHom r.map.toAddMonoidHom h.inj h.onto h.exact
  change Function.Surjective (h2 r).toAddMonoidHom
  apply AddMonoidHom.range_eq_top.mp
  apply AddSubgroup.eq_top_of_card_eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos b.posZ a.pos2)
  rw [← card_H2_range h,a.card,b.card,c.card,hm]
  ring

/-- A lift of the class can be corrected by a coboundary. -/
theorem z2_surj (a : Euler A) (b : Euler B) (c : Euler C) :
    Function.Surjective (z2 r) := by
  intro f
  obtain ⟨y,hy⟩ := h2_surj h a b c (class2 C f)
  obtain ⟨g,rfl⟩ := B.d1.range.mkQ_surjective y
  change class2 C (z2 r g) = class2 C f at hy
  have zero : class2 C (z2 r g - f) = 0 := by rw [map_sub,hy,sub_self]
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp zero
  obtain ⟨t,ht⟩ := c1_surj h x
  refine ⟨g-B.d1 t,?_⟩
  rw [map_sub,zd,ht,hx,sub_sub_cancel]
end GlobalProof.FF.GlobalLong
end
