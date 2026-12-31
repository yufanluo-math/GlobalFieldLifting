module

public import NewProof.SelmerPairing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Fixed support after termination

A single arithmetic pairing and one system of local cocycles suffice.
The upper lifting problem is constructed from each stage, reduced on
all components, and corrected at depth a=m−W+1. The final representation
has the prescribed determinant over the original complete ring.
-/

noncomputable section
namespace NewProof.Selmer.Support
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6500

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
    [∀ v, IsTopologicalGroup (L v)]
    {π : R} {N W m a₀ : ℕ} {S : Support π I G L}

local notation "A" n => PrincipalAdicQuotient π n

/-- Equation `eq:family`, restricted to the required width W. It is imposed
on the actual integral family members and on all local group elements. -/
def Realizes (S : Support π I G L) (a₀ : ℕ)
    {F : Family π I G L W} (Z : Conditions F) : Prop :=
  ∀ v, ∀ σ ∈ S.family v, ∀ a, a₀ ≤ a → ∀ ha : W ≤ a, ∀ z : Z v,
    ∃ τ ∈ S.family v, ∀ x,
      GeneralLinearGroup.map (principalAdicMk π (a+W)) (τ x) =
      insertSectionCoefficient (principalTraceZeroExp π a W ha) (z.val.val x) *
        GeneralLinearGroup.map (principalAdicMk π (a+W)) (σ x)

omit [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] [∀ v, TopologicalSpace (L v)] in
private lemma transport_stage {n a : ℕ} (P : S.Stage m) (Q : S.Stage n)
    (eq : n = m+1) (ha : a ≤ m) (h : agree Q P (show a ≤ n by omega) ha) :
    ∃ U : S.Stage (m+1), agree U P (show a ≤ m+1 by omega) ha := by
  subst n
  exact ⟨Q,h⟩

variable [IsDomain R] [TopologicalSpace R] [Fintype V]
    {B : Type} [AddCommGroup B] [Module R B] [Module (PrincipalAdicQuotient π W) B]
    [IsScalarTower R (PrincipalAdicQuotient π W) B]

/-- A successor preserving the initial action is obtained from exact
local changes, the duality inputs, and annihilation of the top layer. -/
theorem successor (hπ : π ≠ 0) (i : I) (top : ContinuousData S)
    (adic : IsAdic (principalAdicIdeal π))
    (width : 2 ≤ W) (prec : max (2*W-1) a₀ ≤ N - (W-1))
    (seed : S.Stage N)
    (Z : Conditions (fixedAction seed top.loc (show W ≤ N by omega)))
    (cobound : ∀ v t, localD (fixedAction seed top.loc (show W ≤ N by omega)) v t ∈ Z v)
    (realize : Realizes (F := fixedAction seed top.loc (show W ≤ N by omega)) S a₀ Z) (dual : Submodule R B)
    (pairing : CompactPairing (F := fixedAction seed top.loc (show W ≤ N by omega)) Z dual) (killed : ∀ y ∈ dual, π ^ (W-1) • y = 0)
    (high : N ≤ m) (P : S.Stage m)
    (h : agree P seed (show 2*W-1 ≤ m by omega) (by omega)) :
    ∃ Q : S.Stage (m+1), agree Q P (show m - (W-1) ≤ m+1 by omega) (by omega) := by
  let F := fixedAction seed top.loc (show W ≤ N by omega)
  let a := m-W+1
  have eq : a+W = m+1 := by unfold a; omega
  have ha : W ≤ a := by unfold a; omega
  have am : a ≤ m := by unfold a; omega
  have deep : a₀ ≤ a := by unfold a; omega
  let D : F.Problem m := upperProblem top adic seed P (h.below (show W ≤ 2*W-1 by omega))
  have mem := shorter_in_range hπ i D width (by omega) Z dual pairing killed
  obtain ⟨p,lc,proj,det,corr⟩ :=
    corrected_matrices hπ i (D.shorten am ha) Z cobound mem
  have mark : ∀ v, ∃ σ ∈ S.family v, ∀ x, p (S.loc v x) =
      GeneralLinearGroup.map (principalAdicMk π (a+W)) (σ x) := by
    intro v
    obtain ⟨z, hz⟩ := corr v
    obtain ⟨τ, ht, test⟩ :=
      realize v (marking P v) (P.mark v).choose_spec.1 a deep ha z
    exact ⟨τ, ht, fun x => (hz x).trans (test x).symm⟩
  let Q : S.Stage (a+W) := ⟨p,lc,det,mark⟩
  apply transport_stage P Q eq
  have base : agree Q P (Nat.le_add_right a W) am := proj
  exact base.below (by unfold a; omega)

/-- Conditional fixed-support conclusion. Arithmetic input consists of
a marked seed, the family realization property, compact duality and
vanishing of the last layer. The successive representations and the
continuous inverse limit are constructed in the proof. -/
theorem fixed_result [IsAdicComplete (principalAdicIdeal π) R]
    (hπ : π ≠ 0) (i : I) (top : ContinuousData S)
    (adic : IsAdic (principalAdicIdeal π))
    (width : 2 ≤ W) (prec : max (2*W-1) a₀ ≤ N - (W-1))
    (seed : S.Stage N)
    (Z : Conditions (fixedAction seed top.loc (show W ≤ N by omega)))
    (cobound : ∀ v t, localD (fixedAction seed top.loc (show W ≤ N by omega)) v t ∈ Z v)
    (realize : Realizes (F := fixedAction seed top.loc (show W ≤ N by omega)) S a₀ Z) (dual : Submodule R B)
    (pairing : CompactPairing (F := fixedAction seed top.loc (show W ≤ N by omega)) Z dual) (killed : ∀ y ∈ dual, π ^ (W-1) • y = 0) :
    ∃ ρ : G →* GL I R, Continuous ρ ∧
      (∀ g, GeneralLinearGroup.det (ρ g) = S.δ g) ∧
      (∀ j, ∀ hj : j + (W-1) ≤ N, ∀ g,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
          red π (show j ≤ N by omega) (seed.P g)) ∧
      ∀ v j, ∃ σ ∈ S.family v, ∀ x,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ (S.loc v x)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) :=
  fixed_limit adic width prec seed (fun _ high P h =>
    successor hπ i top adic width prec seed Z cobound realize dual pairing killed high P h)

#print axioms fixed_result

#print axioms successor
end NewProof.Selmer.Support
