module

public import NewProof.SelmerVector
public import NewProof.SelmerBound
public import NewProof.SelmerPrime

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A single finite quotient carrying all the short actions

The same integral matrix action realizes both coefficient inclusions
and reductions. This supplies the detection data at b+1 and comparison
of invariants at W and W−1.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit.SeedRootPowerLayers

variable {R I Γ J G X : Type} [CommRing R] [DecidableEq I] [Fintype I]
  [Group Γ] [Group J] [Group G] [TopologicalSpace G] [TopologicalSpace Γ]
  [AddCommGroup X] [Module R X] {π : R} {W i j k b : ℕ}
  {r : Γ →* J} {ρ : Γ →* GL I R} {q : G →* J}

/-- All matrix images are read on J through the wide precision. -/
structure Shared (r : Γ →* J) (ρ : Γ →* GL I R) (π : R) (W : ℕ) where
  width : 2 ≤ W
  onto : Function.Surjective r
  lc : IsLocallyConstant (r : Γ → J)
  matrix : ∀ j, J →* GL I (Coeff π j)
  read : ∀ j, j ≤ 2*W-1 → ∀ g,
    matrix j (r g) = GeneralLinearGroup.map (algebraMap R (Coeff π j)) (ρ g)

namespace Shared
variable (A : Shared r ρ π W) (e : X ≃ₗ[R] (I → R))

abbrev act (j : ℕ) : J →* (PowerLayer (V := X) π j ≃ₗ[R] PowerLayer (V := X) π j) :=
  vectorAction (latticeEquiv e π j) (A.matrix j)

abbrev coeff (hq : IsLocallyConstant (q : G → J)) (j : ℕ) : Action R G :=
  inflated q hq (A.act e j)

/-- Coordinates on the compact source, with the actual quotient action. -/
def model (hj : j ≤ 2*W-1) : Coordinates (A.coeff e A.lc j) ρ π j where
  coord := latticeEquiv e π j
  equiv g x := by
    change latticeEquiv e π j (A.act e j (r g) x) = _ *ᵥ latticeEquiv e π j x
    rw [← A.read j hj g]
    exact vector_apply (latticeEquiv e π j) (A.matrix j) (r g) x

lemma reduce (ik : i ≤ k) (hk : k ≤ 2*W-1) (t : J) (x : PowerLayer (V := X) π k) :
    layerReduction π ik (A.act e k t x) = A.act e i t (layerReduction π ik x) := by
  obtain ⟨g,rfl⟩ := A.onto t
  obtain ⟨x,rfl⟩ := layerProjection_surjective π k x
  rw [act,act,matrix_layer e _ _ (ρ g) (A.read k hk g),layerReduction_apply_projection,
    layerReduction_apply_projection,matrix_layer e _ _ (ρ g) (A.read i (ik.trans hk) g)]

lemma include_layer (ik : i ≤ k) (hk : k ≤ 2*W-1) (t : J) (x : PowerLayer (V := X) π i) :
    incl π ik (A.act e i t x) = A.act e k t (incl π ik x) := by
  obtain ⟨x,rfl⟩ := red_surjective π ik x
  rw [← A.reduce e ik hk,incl_red,incl_red,map_smul]

def detection (bound : CompactBound ρ π b) (fit : b < W) :
    DetectionData π W b r A.lc (A.act e W) (PowerLayer (V := X) π (b+1)) where
  small := A.act e (b+1)
  red := layerReduction π (show b+1 ≤ W by omega)
  inc := incl π (show b+1 ≤ W by omega)
  reduction := A.reduce e _ (by omega)
  inclusion := A.include_layer e _ (by omega)
  composition x := by
    rw [incl_red,Nat.sub_sub]
  killed := bound.killed (b+1) _ (A.model e (by omega))

lemma stable (bound : CompactBound ρ π b) (fit : b < W)
    (hq : IsLocallyConstant (q : G → J)) (sq : Function.Surjective q) :
    len R (A.coeff e hq W).H0 = len R (A.coeff e hq (W-1)).H0 :=
  (same_H0 hq A.lc sq A.onto (A.act e W)).trans
    ((bound.stable W (by omega) (W-1) (by omega) _ _
      (A.model e (by omega)) (A.model e (by omega))).trans
        (same_H0 hq A.lc sq A.onto (A.act e (W-1))).symm)

lemma trivial (t : J) (h : A.matrix j t = 1) (x : PowerLayer (V := X) π j) :
    A.act e j t x = x := by
  apply (latticeEquiv e π j).injective
  rw [act, vector_apply,h,Units.val_one,one_mulVec]

#print axioms detection
#print axioms stable
end Shared
end NewProof.Selmer
