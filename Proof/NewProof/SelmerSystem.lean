module

public import NewProof.SelmerCoefficient
public import NewProof.SelmerTower
public import NewProof.SelmerLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Selmer towers from coefficient sequences

This constructor supplies all ambient exactness and naturality fields
of the length calculation using the coefficient maps themselves.
-/

noncomputable section
namespace NewProof.Selmer

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] {π : R} {W : ℕ}

/-- Only coefficient-level exactness and squares occur here.
H⁰ is automatically finite for finite coefficients. -/
structure System (G : Type) [Group G] [TopologicalSpace G] (π : R) (W : ℕ) where
  width : 2 ≤ W
  coeff : ℕ → Action R G
  finite : ∀ j, Finite (coeff j).M
  finiteH1 : ∀ j, Finite (coeff j).H1
  inc : ∀ i k, (coeff i).Hom (coeff k)
  red : ∀ k j, (coeff k).Hom (coeff j)
  seq : ∀ i j k, 0 < i → 0 < j → i+j = k → k ≤ 2*W-1 →
    Action.Exact (inc i k) (red k j)
  left : ∀ x, (red (W+(W-1)) (1+(W-1))).map ((inc W (W+(W-1))).map x) =
    (inc 1 (1+(W-1))).map ((red W 1).map x)
  right : ∀ x, (red (1+(W-1)) (W-1)).map ((red (W+(W-1)) (1+(W-1))).map x) =
    (red (W+(W-1)) (W-1)).map x
  composite : ∀ x, (inc 1 W).map ((red W 1).map x) = π ^ (W-1) • x

namespace System
variable (D : System G π W)

/-- Arbitrary extensions of the diagram outside the positive widths
through 2W−1 play no role in the argument. -/
def connecting (i j : ℕ) : (D.coeff j).H0 →ₗ[R] (D.coeff i).H1 :=
  if h : 0 < i ∧ 0 < j ∧ i+j ≤ 2*W-1 then
    (D.seq i j (i+j) h.1 h.2.1 rfl h.2.2).connecting
  else 0

/-- A system of global conditions with the pullback property suffices. -/
def toTower (F : ∀ j, Submodule R (D.coeff j).H1)
    (pull : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → F i = (F k).comap (D.inc i k).h1) :
    Tower π W where
  H0 j := ModuleCat.of R (D.coeff j).H0
  H1 j := ModuleCat.of R (D.coeff j).H1
  finite0 j := by
    have : Finite (D.coeff j).M := D.finite j
    exact inferInstanceAs (Finite (D.coeff j).H0)
  finite1 := D.finiteH1
  sel := F
  inc0 i k := (D.inc i k).h0
  inc1 i k := (D.inc i k).h1
  red0 k j := (D.red k j).h0
  red1 k j := (D.red k j).h1
  boundary := D.connecting
  segment := by
    intro i j k hi hj eq hk
    subst k
    have e := D.seq i j (i+j) hi hj rfl hk
    rw [connecting, dif_pos (show 0 < i ∧ 0 < j ∧ i+j ≤ 2*W-1 from ⟨hi,hj,hk⟩)]
    exact ⟨(D.inc i (i+j)).h0_injective e.inj, e.exact_h0, e.exact_red_connecting,
      e.exact_connecting_inc,e.exact_h1⟩
  pull := pull
  natural := by
    intro x
    have hw := D.width
    have pos : 0 < W := by omega
    have prev : 0 < W-1 := by omega
    have high : W+(W-1) ≤ 2*W-1 := by omega
    have low : 1+(W-1) ≤ 2*W-1 := by omega
    rw [connecting, dif_pos (show 0 < W ∧ 0 < W-1 ∧ W+(W-1) ≤ 2*W-1 from ⟨pos,prev,high⟩),
      connecting, dif_pos (show 0 < 1 ∧ 0 < W-1 ∧ 1+(W-1) ≤ 2*W-1 from ⟨by omega,prev,low⟩)]
    exact (D.seq 1 (W-1) _ (by omega) prev rfl low).natural
      (D.seq W (W-1) _ pos prev rfl high) (D.red W 1)
      (D.red (W+(W-1)) (1+(W-1))) D.left D.right x
  composite := (D.red W 1).h1_composite (D.inc 1 W) _ D.composite

end System

namespace Action
variable {U : Type} [Group U] [TopologicalSpace U]
    (A : Action R G) (loc : U →* G) (hloc : Continuous loc)

def restrict : Action R U where
  M := A.M
  act := A.act.comp loc
  lc x := (A.lc x).comp_continuous hloc

def resZ : A.cycles →ₗ[R] (A.restrict loc hloc).cycles where
  toFun f := ⟨f.val ∘ loc, f.property.1.comp_continuous hloc, fun x y => by
    change f.val (loc (x*y)) = f.val (loc x) + A.act (loc x) (f.val (loc y))
    rw [map_mul,f.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res : A.H1 →ₗ[R] (A.restrict loc hloc).H1 :=
  A.d.range.mapQ (A.restrict loc hloc).d.range (A.resZ loc hloc) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩)

variable {A} {B C : Action R G}

def Hom.localize (u : A.Hom B) : (A.restrict loc hloc).Hom (B.restrict loc hloc) :=
  ⟨u.map, fun g x => u.equiv (loc g) x⟩

lemma Hom.res_square (u : A.Hom B) (x : A.H1) :
    B.res loc hloc (u.h1 x) = (u.localize loc hloc).h1 (A.res loc hloc x) := by
  obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
  rfl

lemma Exact.localize {i : A.Hom B} {r : B.Hom C} (h : Exact i r) :
    Exact (i.localize loc hloc) (r.localize loc hloc) := ⟨h.inj,h.onto,h.exact⟩

end Action
#print axioms System.toTower
#print axioms Action.Hom.res_square
end NewProof.Selmer
