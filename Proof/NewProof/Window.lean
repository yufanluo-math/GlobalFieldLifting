module

public import NewProof.WindowClass

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 2.2. The comparison is induced by a map of the two extensions,
and holds on a single continuous cocycle including all local components. -/
noncomputable section
namespace NewProof.Window.Family.Problem
open Matrix LiftingAudit
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {l a m : ℕ} {F : Family π I G L l} (D : F.Problem m)

local notation "A" n => PrincipalAdicQuotient π n
local notation "T" => principalTraceZero I (A l)

/-- The representation, determinant and all local homomorphisms are
reduced. A different local marking would change the comparison. -/
def shorten (ha : a ≤ m) (hl : l ≤ a) : F.Problem a where
  width := hl
  P := (red π ha).comp D.P
  δ := (redU π (Nat.add_le_add_right ha l)).comp D.δ
  σ v := (red π (Nat.add_le_add_right ha l)).comp (D.σ v)
  cP := D.cP.comp (red π ha)
  cδ := D.cδ.comp (redU π (Nat.add_le_add_right ha l))
  cσ v := (D.cσ v).comp (red π (Nat.add_le_add_right ha l))
  act g := (red_comp π hl ha (D.P g)).trans (D.act g)
  det g := by
    change redU π (Nat.le_add_right a l) (redU π (Nat.add_le_add_right ha l) (D.δ g)) =
      GeneralLinearGroup.det (red π ha (D.P g))
    rw [red_det, ← D.det, redU_comp, redU_comp]
  localP v x := by
    change red π (Nat.le_add_right a l) (red π (Nat.add_le_add_right ha l) (D.σ v x)) =
      red π ha (D.P (F.loc v x))
    rw [← D.localP v x, red_comp, red_comp]
  localδ v x := by
    change GeneralLinearGroup.det (red π (Nat.add_le_add_right ha l) (D.σ v x)) =
      redU π (Nat.add_le_add_right ha l) (D.δ (F.loc v x))
    rw [red_det, D.localδ]

variable {D}
def Section.shorten (s : D.Section) (ha : a ≤ m) (hl : l ≤ a) : (D.shorten ha hl).Section where
  s g := red π (Nat.add_le_add_right ha l) (s.s g)
  lc := s.lc.comp (red π (Nat.add_le_add_right ha l))
  unit := by rw [s.unit, map_one]
  proj g := by
    change red π (Nat.le_add_right a l) (red π (Nat.add_le_add_right ha l) (s.s g)) =
      red π ha (D.P g)
    rw [← s.proj, red_comp, red_comp]
  det g := by
    rw [red_det, s.det]
    rfl

theorem Computes.shorten {s : D.Section} {z : F.cycles}
    (h : Computes s z) (ha : a ≤ m) (hl : l ≤ a) :
    Computes (s.shorten ha hl) (principalAdicMk π l (π ^ (m - a)) • z) := by
  constructor
  · intro g k
    have t := congrArg (red π (Nat.add_le_add_right ha l)) (h.glob g k)
    rw [map_mul, map_mul, kernel_shorten π ha hl] at t
    exact t
  · intro v x
    have t := congrArg (red π (Nat.add_le_add_right ha l)) (h.loc v x)
    rw [map_mul, kernel_shorten π ha hl] at t
    exact t

variable [IsDomain R] (D) (hπ : π ≠ 0) (i : I)

/-- Comparison for every intervening exponent, before specializing a. -/
theorem comparison (ha : a ≤ m) (hl : l ≤ a) :
    (D.shorten ha hl).obstruction hπ i =
      principalAdicMk π l (π ^ (m - a)) • D.obstruction hπ i := by
  obtain ⟨s⟩ := D.has_section i
  obtain ⟨z, h⟩ := exists_cycle hπ s
  rw [class_eq _ hπ i (h.shorten ha hl), class_eq D hπ i h, map_smul]

/-- Both identifications use the same coefficient module T_l. The lower
extension has top level a + l = m + 1. -/
theorem lemma_2_2 (hl : 2 ≤ l) (hm : 2*l-1 ≤ m) :
    let a := m-l+1
    a+l = m+1 ∧ (D.shorten (a := a) (by dsimp [a]; omega) (by dsimp [a]; omega)).obstruction hπ i =
      (principalAdicMk π l π) ^ (l-1) • D.obstruction hπ i := by
  dsimp only
  constructor
  · omega
  · rw [comparison, map_pow, show m-(m-l+1) = l-1 by omega]

/-- The only input used for the pairing is compatibility of its two
scalar actions. The statement applies to any additive target and thus to
the Cartier pairing with values in Q_p/Z_p. -/
theorem pairs_zero (hl : 2 ≤ l) (hm : 2*l-1 ≤ m)
    {B C : Type} [AddCommGroup B] [Module (A l) B] [AddCommGroup C]
    (pair : F.H2c →+ (B →+ C))
    (balanced : ∀ (r : A l) (x : F.H2c) (y : B), pair (r • x) y = pair x (r • y))
    (y : B) (hy : (principalAdicMk π l π) ^ (l-1) • y = 0) :
    pair ((D.shorten (a := m-l+1) (by omega) (by omega)).obstruction hπ i) y = 0 := by
  rw [(lemma_2_2 D hπ i hl hm).2, balanced, hy, map_zero]

#print axioms comparison
#print axioms lemma_2_2
#print axioms pairs_zero
end NewProof.Window.Family.Problem
end
