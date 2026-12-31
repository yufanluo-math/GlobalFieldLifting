module

public import NewProof.SelmerCup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Functoriality of local H¹ pairings

The invariant of the cup-product cochain is independent of the
chosen ramification quotient. This also gives naturality under
adjoint maps of coefficient modules at different precisions.
-/
noncomputable section
namespace NewProof.Selmer.CupFormula

variable {R H E E' : Type} [CommRing R] [Group H] [TopologicalSpace H]
  {T D T' D' : Action R H}
  {ev : T.M → D.M → E} {inv : (H → H → E) → RationalCircle}
  {ev' : T'.M → D'.M → E'} {inv' : (H → H → E') → RationalCircle}
  {P : Pairing R T.H1 D.H1 RationalCircle} {P' : Pairing R T'.H1 D'.H1 RationalCircle}

lemma map (cup : CupFormula ev inv P) {e : T'.M → D'.M → E}
    (cup' : CupFormula e inv P') (m : T.Hom T') (n : D.Hom D')
    (same : ∀ x y, e (m.map x) (n.map y) = ev x y) (x : T.H1) (y : D.H1) :
    P'.pair (m.h1 x) (n.h1 y) = P.pair x y := by
  obtain ⟨x,rfl⟩ := T.d.range.mkQ_surjective x
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
  apply (cup' (m.z x) (n.z y)).trans
  apply Eq.trans _ (cup x y).symm
  apply congrArg inv
  funext g h
  change e (m.map (x.val g)) (D'.act g (n.map (y.val h))) = _
  rw [← n.equiv,same]

lemma adjoint (cup : CupFormula ev inv P) (cup' : CupFormula ev' inv' P')
    (m : T.Hom T') (n : D'.Hom D) (inc : E' → E)
    (same : ∀ x y, ev x (n.map y) = inc (ev' (m.map x) y))
    (restrict : ∀ x : T'.cycles, ∀ y : D'.cycles,
      inv (fun g h => inc (ev' (x.val g) (D'.act g (y.val h)))) =
      inv' (fun g h => ev' (x.val g) (D'.act g (y.val h))))
    (x : T.H1) (y : D'.H1) : P.pair x (n.h1 y) = P'.pair (m.h1 x) y := by
  obtain ⟨x,rfl⟩ := T.d.range.mkQ_surjective x
  obtain ⟨y,rfl⟩ := D'.d.range.mkQ_surjective y
  apply (cup x (n.z y)).trans
  apply Eq.trans _ ((restrict (m.z x) y).trans (cup' (m.z x) y).symm)
  apply congrArg inv
  funext g h
  change ev (x.val g) (D.act g (n.map (y.val h))) = _
  rw [← n.equiv,same]
  rfl

#print axioms map
#print axioms adjoint
end NewProof.Selmer.CupFormula
