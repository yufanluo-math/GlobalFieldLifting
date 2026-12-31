module

public import NewProof.SelmerShared
public import NewProof.SelmerWideSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cohomology systems on the finite joint quotient

The underlying quotient maps and exactness are the wide system's.
The actions at every width are exhibited as pullbacks from the same
finite quotient. This keeps the cohomology groups used for counting
and those used for detection identical.
-/

noncomputable section
namespace NewProof.Selmer.Shared
open Matrix LiftingAudit.SeedRootPowerLayers

variable {R I Γ J G X : Type} [CommRing R] [DecidableEq I] [Fintype I]
  [Group Γ] [Group J] [Group G] [TopologicalSpace G] [TopologicalSpace Γ]
  [AddCommGroup X] [Module R X] {π : R} {W i j k : ℕ}
  {r : Γ →* J} {ρ : Γ →* GL I R} {q : G →* J}
  (A : Shared r ρ π W) (e : X ≃ₗ[R] (I → R)) (hq : IsLocallyConstant (q : G → J))

def wide : Wide G X π W where
  width := A.width
  top := (A.act e (2*W-1)).comp q
  orbits x := hq.comp (fun t => A.act e (2*W-1) t x)

def inclusion (i k : ℕ) : (A.coeff e hq i).Hom (A.coeff e hq k) where
  map := ((A.wide e hq).inclusion i k).map
  equiv := by
    intro g x
    by_cases h : i ≤ k ∧ k ≤ 2*W-1
    · rw [Wide.inclusion_eq _ h.1 h.2]
      exact A.include_layer e h.1 h.2 (q g) x
    · rw [Wide.inclusion,dif_neg h]
      exact (map_zero _).symm

def reduction (k j : ℕ) : (A.coeff e hq k).Hom (A.coeff e hq j) where
  map := ((A.wide e hq).reduction k j).map
  equiv := by
    intro g x
    by_cases h : j ≤ k ∧ k ≤ 2*W-1
    · rw [Wide.reduction_eq _ h.1 h.2]
      exact A.reduce e h.1 h.2 (q g) x
    · rw [Wide.reduction,dif_neg h]
      exact (map_zero _).symm

variable [IsDomain R] [Module.IsTorsionFree R X] [Module.Finite R X]
  [Finite (R ⧸ Ideal.span {π})]

def system (hπ : π ≠ 0) (fin : ∀ j, Finite (A.coeff e hq j).H1) : System G π W where
  width := A.width
  coeff := A.coeff e hq
  finite := finite_layer (V := X) π
  finiteH1 := fin
  inc := A.inclusion e hq
  red := A.reduction e hq
  seq := by
    intro i j k _ _ eq hk
    have h := (A.wide e hq).exact_coeff hπ eq hk
    exact ⟨h.inj,h.onto,h.exact⟩
  left := (A.wide e hq).left_square
  right := (A.wide e hq).right_square
  composite := by
    have := A.width
    intro x
    change ((A.wide e hq).inclusion 1 W).map (((A.wide e hq).reduction W 1).map x) = _
    rw [Wide.inclusion_eq _ (by omega) (by omega),Wide.reduction_eq _ (by omega) (by omega)]
    exact incl_red _ _

#print axioms system
end NewProof.Selmer.Shared
