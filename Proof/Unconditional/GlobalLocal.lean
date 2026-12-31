module

public import Unconditional.GlobalTranspose
public import Unconditional.GlobalKernel
public import Unconditional.GlobalEfface

@[expose] public section


/-!
# From degree-one Tate duality to local effacement

The kernel of H²(A) → H²(B) injects into the characters of H⁰(A^D).
The injection is onto whenever the restriction of invariant characters
of B is zero. Comparing with any finite effacement therefore proves
that the map on H² is zero.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem cl_onto {R G : Type} [Group G] [TopologicalSpace G] [CommRing R] (T : Selmer.Action R G) :
    Function.Surjective T.cl := T.d.range.mkQ_surjective

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  {A B C D E F : Selmer.Action ℤ G}
  {inv : (G → G → RationalCircle) → RationalCircle}
  (law : LocalTate G ℤ ε inv) (eul : AllEuler G ℤ (p^j))
  (a : FiniteDual A D ε j) (b : FiniteDual B E ε j) (c : FiniteDual C F ε j)
  (i : A.Hom B) (r : B.Hom C)

def swapDual : FiniteDual D A ε j where
  finiteT := a.finiteD
  finiteD := a.finiteT
  torsionT := a.torsionD
  torsionD := a.torsionT
  e := ⟨a.e.pair.flip,fun s y x => (a.e.balanced s x y).symm⟩
  perfect := by
    haveI := a.finiteD
    exact left_perfect _ a.perfect
  twist g y x := a.twist g x y

include a law eul in
theorem local_perfect :
    ∃ t : A.H1 →+ Char D.H1, Function.Bijective t.flip ∧
      ∀ (x : A.cycles) (y : D.cycles), t (A.cl x) (D.cl y) = inv (cup a x y) := by
  haveI := (eul A a.finiteT a.torsionT).fin1
  haveI := (eul D a.finiteD a.torsionD).fin1
  haveI := char_finite A.H1
  haveI := char_finite D.H1
  obtain ⟨t,it,ft⟩ := law.tate A D j a
  obtain ⟨s,is,_⟩ := law.tate D A j (swapDual a)
  have le : Nat.card (Char A.H1) ≤ Nat.card D.H1 := by
    rw [char_card,← char_card D.H1]
    exact Nat.card_le_card_of_injective s.flip is
  refine ⟨t,⟨it,AddMonoidHom.range_eq_top.mp ?_⟩,ft⟩
  apply AddSubgroup.eq_top_of_card_eq
  rw [← card_inj _ it]
  exact Nat.le_antisymm (Nat.card_le_card_of_injective _ it) le

include law eul a b c in
theorem local_kernel (h : Selmer.Action.Exact i r) :
    ∃ w : (h2 i).toAddMonoidHom.ker →+ Char D.H0, Function.Injective w ∧
      ((∀ x : E.H0, (tr a b i).h0 x = 0) → Function.Surjective w) := by
  let ht := tr_exact a b c i r h
  haveI := a.finiteD
  haveI := (eul F c.finiteD c.torsionD).fin1
  obtain ⟨P,hP,fP⟩ := local_perfect law eul b
  obtain ⟨Q,hQ,fQ⟩ := local_perfect law eul c
  have adj : ∀ x y, Q (r.h1 x) y = P x ((tr b c r).h1 y) := by
    intro x y
    obtain ⟨x,rfl⟩ := cl_onto B x
    obtain ⟨y,rfl⟩ := cl_onto F y
    rw [r.on_class,(tr b c r).on_class,fP,fQ]
    apply congrArg inv
    funext g k
    change c.e.pair (r.map (x.val g)) (F.act g (y.val k)) =
      b.e.pair (x.val g) (E.act g ((tr b c r).map (y.val k)))
    rw [← (tr b c r).equiv,tr_ev]
  obtain ⟨w,inj,onto⟩ := pair_tail P Q r.h1.toAddMonoidHom (tr b c r).h1.toAddMonoidHom
    ht.connecting.toAddMonoidHom hP.1 hQ adj ht.exact_connecting_inc
    (conn2 h).toAddMonoidHom (conn2_onto h) (conn2_exact h)
  refine ⟨w,inj,fun hz => onto ?_ inferInstance inferInstance⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (ht.exact_red_connecting _).mp hx
  exact hz y

variable [CompactSpace G] (hc : Continuous ε)
include a law eul hc in
theorem local_upper : Nat.card A.H2 ≤ Nat.card (Char D.H0) := by
  haveI := a.finiteT
  haveI := a.finiteD
  haveI := char_finite D.H0
  haveI : Finite A.H2 :=
    Nat.finite_of_card_ne_zero (eul A a.finiteT a.torsionT).pos2.ne'
  obtain ⟨B,i,fin,k,inj,zero⟩ := efface A a.torsionT
  let b := dualPair B k fin hc
  let c := dualPair (cok i) (kill_cok i _ k) (quotientFinite i) hc
  obtain ⟨w,hw,_⟩ := local_kernel law eul a b c i (proj i) (quotientExact i inj)
  exact Nat.card_le_card_of_injective (fun x => w ⟨x,zero x⟩)
    (fun _ _ h => congrArg Subtype.val (hw h))

include a b law eul hc in
theorem local_zero (inj : Function.Injective i.map)
    (hz : ∀ x : E.H0, (tr a b i).h0 x = 0) : ∀ x, h2 i x = 0 := by
  haveI := b.finiteT
  haveI : Finite A.H2 :=
    Nat.finite_of_card_ne_zero (eul A a.finiteT a.torsionT).pos2.ne'
  let c := dualPair (cok i) (kill_cok i _ b.torsionT) (quotientFinite i) hc
  obtain ⟨w,hw,onto⟩ := local_kernel law eul a b c i (proj i) (quotientExact i inj)
  have card : Nat.card (h2 i).toAddMonoidHom.ker = Nat.card A.H2 := by
    apply Nat.le_antisymm (Nat.card_le_card_of_injective _ (Subtype.val_injective))
    rw [Nat.card_congr (Equiv.ofBijective w ⟨hw,onto hz⟩)]
    exact local_upper law eul a hc
  have top : (h2 i).toAddMonoidHom.ker = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ card
  intro x
  change x ∈ (h2 i).toAddMonoidHom.ker
  rw [top]
  exact AddSubgroup.mem_top x

#print axioms local_zero
end GlobalProof.FF.GlobalLong
end
