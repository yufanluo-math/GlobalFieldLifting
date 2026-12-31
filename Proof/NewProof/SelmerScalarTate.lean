module

public import NewProof.SelmerScalarVanish
public import NewProof.SelmerLaws

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Ordinary local duality on finite Cartier dual pairs

An additive local cup product, its nondegeneracy and the usual
vanishing of scalar coboundaries suffice. Balancing over the
coefficient ring follows from the formula on cocycles.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 290000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {T D : Action R G} {p m j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}


structure LocalTate (G : Type) [Group G] [TopologicalSpace G] (R : Type) [CommRing R]
    (ε : G →* ℤ_[p]ˣ) (inv : (G → G → RationalCircle) → RationalCircle) : Prop where
  boundaries : KillsBoundaries ε inv
  tate : ∀ (T D : Action R G) (j : ℕ) (e : FiniteDual T D ε j),
    ∃ t : T.H1 →+ D.H1 →+ RationalCircle, Function.Injective t.flip ∧
      ∀ (x : T.cycles) (y : D.cycles), t (T.cl x) (D.cl y) = inv (cup e x y)

theorem LocalTate.pairing {inv : (G → G → RationalCircle) → RationalCircle}
    (law : LocalTate G R ε inv) (e : FiniteDual T D ε j) :
    ∃ t : Pairing R T.H1 D.H1 RationalCircle, Function.Injective t.pair.flip ∧
      CupFormula (T := T) (D := D) (fun a b => e.e.pair a b) inv t := by
  obtain ⟨t,inj,h⟩ := law.tate T D j e
  have balanced (a : R) (x : T.H1) (y : D.H1) : t x (a • y) = t (a • x) y := by
    obtain ⟨x,rfl⟩ := T.d.range.mkQ_surjective x
    obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
    change t (T.cl x) (a • D.cl y) = t (a • T.cl x) (D.cl y)
    rw [← map_smul,← map_smul,h,h]
    apply congrArg inv
    funext g k
    change e.e.pair (x.val g) (D.act g (a • y.val k)) =
      e.e.pair (a • x.val g) (D.act g (y.val k))
    rw [map_smul,e.e.balanced]
  exact ⟨⟨t,balanced⟩,inj,h⟩

def localDual {H : Type} [Group H] [TopologicalSpace H] (e : FiniteDual T D ε j)
    (m : H →* G) (hm : Continuous m) (χ : H →* ℤ_[p]ˣ) (hc : ε.comp m = χ) :
    FiniteDual (T.restrict m hm) (D.restrict m hm) χ j where
  finiteT := e.finiteT
  finiteD := e.finiteD
  torsionT := e.torsionT
  torsionD := e.torsionD
  e := e.e
  perfect := e.perfect
  twist x a b := by rw [← hc]; exact e.twist (m x) a b

#print axioms LocalTate.pairing
end NewProof.Selmer.Standard
