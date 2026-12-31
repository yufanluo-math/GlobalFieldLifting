module

public import NewProof.Window
public import PrincipalAdicFullLiftContinuous433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Passage from the integral local lifts of Lemma 2.2 to the two
finite problems. The absolute Galois and decomposition groups need only
their structures as topological groups and their restriction maps. -/
noncomputable section
namespace NewProof.Window
open Matrix LiftingAudit Topology
open scoped MatrixGroups
set_option maxRecDepth 6500
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {m l : ℕ} [TopologicalSpace R]

local notation "A" n => PrincipalAdicQuotient π n

structure Integral (π : R) (I G : Type) [Fintype I] [DecidableEq I] [Group G]
    [TopologicalSpace G] (L : V → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
    (m : ℕ) where
  loc : ∀ v, L v →* G
  hloc : ∀ v, Continuous (loc v)
  ρ : G →* GL I (PrincipalAdicQuotient π m)
  δ : G →* Rˣ
  σ : ∀ v, L v →* GL I R
  cρ : IsLocallyConstant (ρ : G → GL I (PrincipalAdicQuotient π m))
  cδ : Continuous δ
  cσ : ∀ v, Continuous (σ v)
  det : ∀ g, Units.map (principalAdicMk π m).toMonoidHom (δ g) = GeneralLinearGroup.det (ρ g)
  lifts : ∀ v x, GeneralLinearGroup.map (principalAdicMk π m) (σ v x) = ρ (loc v x)
  fixed : ∀ v x, GeneralLinearGroup.det (σ v x) = δ (loc v x)

namespace Integral
variable (D : Integral π I G L m) (h : IsAdic (principalAdicIdeal π))

def family (width : l ≤ m) : Family π I G L l :=
  ⟨D.loc, D.hloc, (red π width).comp D.ρ, D.cρ.comp (red π width)⟩

include h in
theorem units_lc (k : ℕ) : IsLocallyConstant
    (fun g => Units.map (principalAdicMk π k).toMonoidHom (D.δ g)) := by
  have hc := (commonError_adicMk_locallyConstant433 π h k).comp_continuous
    (Units.continuous_val.comp D.cδ)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [hc.eventually_eq g] with x hx
  exact Units.ext hx

def problem (width : l ≤ m) : (D.family width).Problem m where
  width := width
  P := D.ρ
  δ := (Units.map (principalAdicMk π (m+l)).toMonoidHom).comp D.δ
  σ v := (GeneralLinearGroup.map (principalAdicMk π (m+l))).comp (D.σ v)
  cP := D.cρ
  cδ := D.units_lc h (m+l)
  cσ v := commonError_fullLift_reduction433 π h (D.σ v) (D.cσ v) (m+l)
  act _ := rfl
  det g := D.det g
  localP v x := D.lifts v x
  localδ v x := (GeneralLinearGroup.map_det (principalAdicMk π (m+l)) (D.σ v x)).trans
    (congrArg (Units.map (principalAdicMk π (m+l)).toMonoidHom) (D.fixed v x))

/-- The assertion in the variables of the manuscript. This proof also
works for arbitrary localization homomorphisms and any adic domain. -/
theorem integral_comparison [IsDomain R] (hπ : π ≠ 0) (i : I) (hl : 2 ≤ l) (hm : 2*l-1 ≤ m) :
    let a := m-l+1
    let P := D.problem h (l := l) (by omega)
    a+l = m+1 ∧
      (P.shorten (a := a) (by dsimp [a]; omega) (by dsimp [a]; omega)).obstruction hπ i =
        principalAdicMk π l π ^ (l-1) • P.obstruction hπ i :=
  (D.problem h (l := l) (by omega)).lemma_2_2 hπ i hl hm

#print axioms integral_comparison
end Integral
end NewProof.Window
end
