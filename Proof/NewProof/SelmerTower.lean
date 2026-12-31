module

public import NewProof.SelmerDescent
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Neighboring coefficient sequences

The H⁰, H¹ and Selmer modules may all vary with precision. Only ambient
cohomology is assumed exact. The input to the neighboring calculation
uses no equation about lengths of the images of reductions.
-/

noncomputable section
namespace NewProof.Selmer

/-- The maps outside the indicated interval are irrelevant. At a
positive width k=i+j the boundary has source H⁰_j and target H¹_i.
The pullback condition is the one proved place by place in SelmerLocal. -/
structure Tower {R : Type} [CommRing R] (π : R) (W : ℕ) where
  H0 : ℕ → ModuleCat.{0} R
  H1 : ℕ → ModuleCat.{0} R
  finite0 : ∀ i, Finite (H0 i)
  finite1 : ∀ i, Finite (H1 i)
  sel : ∀ i, Submodule R (H1 i)
  inc0 : ∀ i k, H0 i →ₗ[R] H0 k
  red0 : ∀ k j, H0 k →ₗ[R] H0 j
  inc1 : ∀ i k, H1 i →ₗ[R] H1 k
  red1 : ∀ k j, H1 k →ₗ[R] H1 j
  boundary : ∀ i j, H0 j →ₗ[R] H1 i
  segment : ∀ i j k, 0 < i → 0 < j → i+j = k → k ≤ 2*W-1 →
    Function.Injective (inc0 i k) ∧ Function.Exact (inc0 i k) (red0 k j) ∧
    Function.Exact (red0 k j) (boundary i j) ∧
    Function.Exact (boundary i j) (inc1 i k) ∧ Function.Exact (inc1 i k) (red1 k j)
  pull : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → sel i = (sel k).comap (inc1 i k)
  natural : ∀ x, red1 W 1 (boundary W (W-1) x) = boundary 1 (W-1) x
  composite : (inc1 1 W).comp (red1 W 1) = LinearMap.lsmul R (H1 W) (π ^ (W-1))

namespace Tower
variable {R : Type} [CommRing R] {π : R} {W : ℕ}

theorem growth (D : Tower π W) (width : 2 ≤ W) :
    len R (layer π (W-1) (D.sel W)) + len R (D.sel (W-1)) = len R (D.sel W) := by
  have : ∀ i, Finite (D.H0 i) := D.finite0
  have : ∀ i, Finite (D.H1 i) := D.finite1
  obtain ⟨inj,ab,bd,di,ir⟩ := D.segment (W-1) 1 W (by omega) (by omega) (by omega) (by omega)
  obtain ⟨inj',ab',bd',di',_⟩ := D.segment 1 (W-1) W (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_,_,_,dj,_⟩ :=
    D.segment W (W-1) (2*W-1) (by omega) (by omega) (by omega) (by omega)
  exact length_layer π (W-1) (D.sel (W-1)) (D.sel W) (D.sel (2*W-1))
    (D.inc0 (W-1) W) (D.red0 W 1) (D.boundary (W-1) 1) (D.inc1 (W-1) W) (D.red1 W 1)
    (D.inc0 1 W) (D.red0 W (W-1)) (D.boundary 1 (W-1)) (D.inc1 1 W)
    (D.inc1 W (2*W-1)) (D.boundary W (W-1))
    inj ab bd di ir inj' ab' bd' di' dj D.natural
    (D.pull _ _ (by omega) (by omega) (by omega))
    (D.pull _ _ (by omega) (by omega) (by omega)) D.composite

/-- Lemma 10.4 in the residue-field dimension formulation. -/
theorem dimension [IsLocalRing R] (D : Tower π W) (width : 2 ≤ W)
    (gen : IsLocalRing.maximalIdeal R = Ideal.span {π})
    (killed : ∀ x ∈ D.sel W, π ^ (W-1+1) • x = 0) :
    let _ := residueAction π (W-1) (D.sel W) gen killed
    Module.finrank (IsLocalRing.ResidueField R) (layer π (W-1) (D.sel W)) =
      len R (D.sel W) - len R (D.sel (W-1)) := by
  have : Finite (D.H1 W) := D.finite1 W
  let _ := residueAction π (W-1) (D.sel W) gen killed
  have g := D.growth width
  have e := dim_layer π (W-1) (D.sel W) gen killed
  omega

/-- The two numerical inputs to the subtraction are Greenberg–Wiles
after the signature calculation and stability of ordinary invariants. -/
def Wiles (A B : Tower π W) (κ j : ℕ) : Prop :=
  (len R (A.sel j) : ℤ) - len R (B.sel j) =
    (len R (A.H0 j) : ℤ) - len R (B.H0 j) + (j : ℤ) * κ

theorem top_balance (A B : Tower π W) (width : 2 ≤ W) (κ : ℕ)
    (hA : len R (A.H0 W) = len R (A.H0 (W-1)))
    (hB : len R (B.H0 W) = len R (B.H0 (W-1)))
    (lower : Wiles A B κ (W-1)) (upper : Wiles A B κ W) :
    len R (layer π (W-1) (A.sel W)) = len R (layer π (W-1) (B.sel W)) + κ := by
  apply balance π (W-1) κ (len R (A.H0 (W-1))) (len R (B.H0 (W-1))) _ _ _ _
    (A.growth width) (B.growth width) lower
  unfold Wiles at upper
  rw [hA, hB] at upper
  rw [show ((W-1 : ℕ) : ℤ) + 1 = W by omega]
  exact upper

#print axioms growth
#print axioms dimension
#print axioms top_balance
end Tower
end NewProof.Selmer
