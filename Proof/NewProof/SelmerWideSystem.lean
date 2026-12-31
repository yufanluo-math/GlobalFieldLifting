module

public import NewProof.SelmerWide

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Construct the entire Selmer coefficient diagram from its widest action. -/

noncomputable section
namespace NewProof.Selmer.Wide
open LiftingAudit.SeedRootPowerLayers

variable {R V G : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Group G] [TopologicalSpace G] {π : R} {i j k W : ℕ}
    (A : Wide G V π W)

def inclusion (i k : ℕ) : (A.coeff i).Hom (A.coeff k) :=
  if h : i ≤ k ∧ k ≤ 2*W-1 then
    ⟨incl π h.1,A.act_incl h.1 h.2⟩
  else ⟨0, fun _ _ => (map_zero _).symm⟩

def reduction (k j : ℕ) : (A.coeff k).Hom (A.coeff j) :=
  if h : j ≤ k ∧ k ≤ 2*W-1 then
    ⟨layerReduction π h.1,A.act_red_small h.1 h.2⟩
  else ⟨0, fun _ _ => (map_zero _).symm⟩

lemma inclusion_eq (ik : i ≤ k) (hk : k ≤ 2*W-1) :
    (A.inclusion i k).map = incl π ik := by
  rw [inclusion,dif_pos ⟨ik,hk⟩]

lemma reduction_eq (jk : j ≤ k) (hk : k ≤ 2*W-1) :
    (A.reduction k j).map = layerReduction π jk := by
  rw [reduction,dif_pos ⟨jk,hk⟩]

lemma left_square (x : (A.coeff W).M) :
    (A.reduction (W+(W-1)) (1+(W-1))).map ((A.inclusion W (W+(W-1))).map x) =
      (A.inclusion 1 (1+(W-1))).map ((A.reduction W 1).map x) := by
  have := A.width
  obtain ⟨x,rfl⟩ := layerProjection_surjective (V := V) π W x
  rw [A.reduction_eq (by omega) (by omega), A.inclusion_eq (by omega) (by omega),
    A.inclusion_eq (by omega) (by omega), A.reduction_eq (by omega) (by omega)]
  change layerProjection π (1+(W-1)) (π ^ (W+(W-1)-W) • x) =
    layerProjection π (1+(W-1)) (π ^ (1+(W-1)-1) • x)
  rw [show W + (W-1) - W = 1 + (W-1) - 1 by omega]

lemma right_square (x : (A.coeff (W+(W-1))).M) :
    (A.reduction (1+(W-1)) (W-1)).map ((A.reduction (W+(W-1)) (1+(W-1))).map x) =
      (A.reduction (W+(W-1)) (W-1)).map x := by
  have := A.width
  obtain ⟨x,rfl⟩ := layerProjection_surjective (V := V) π (W+(W-1)) x
  rw [A.reduction_eq (by omega) (by omega), A.reduction_eq (by omega) (by omega),
    A.reduction_eq (by omega) (by omega)]
  rfl

variable [IsDomain R] [Module.IsTorsionFree R V]

lemma exact_coeff (hπ : π ≠ 0) (eq : i+j=k) (hk : k ≤ 2*W-1) :
    Action.Exact (A.inclusion i k) (A.reduction k j) := by
  have ik : i ≤ k := by omega
  have jk : j ≤ k := by omega
  refine ⟨?_,?_,?_⟩
  · rw [A.inclusion_eq ik hk]
    exact incl_injective hπ _
  · rw [A.reduction_eq jk hk]
    exact red_surjective π _
  · rw [A.inclusion_eq ik hk,A.reduction_eq jk hk]
    exact quotient_exact π eq

variable [Module.Finite R V] [Finite (R ⧸ Ideal.span {π})]

/-- Finiteness of global H¹ with finite coefficients is the only
cohomological hypothesis on the group. -/
def system (hπ : π ≠ 0) (fin : ∀ j, Finite (A.coeff j).H1) : System G π W where
  width := A.width
  coeff := A.coeff
  finite := finite_layer (V := V) π
  finiteH1 := fin
  inc := A.inclusion
  red := A.reduction
  seq _ _ _ _ _ eq hk := A.exact_coeff hπ eq hk
  left := A.left_square
  right := A.right_square
  composite := by
    have := A.width
    intro x
    rw [A.inclusion_eq (by omega) (by omega), A.reduction_eq (by omega) (by omega)]
    exact incl_red _ _

#print axioms exact_coeff
#print axioms system
end NewProof.Selmer.Wide
