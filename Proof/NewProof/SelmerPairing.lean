module

public import NewProof.SelmerCorrection
public import NewProof.SelmerBridge
public import NewProof.SelmerConePairing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Putting the two widths together

The pairing is evaluated on the actual continuous compact obstruction.
The local pairing tests are given on permitted cocycles via restriction.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6500

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {W m : ℕ} {F : Family π I G L W}
  {B : Type} [AddCommGroup B] [Module R B] [Module (PrincipalAdicQuotient π W) B]
  [IsScalarTower R (PrincipalAdicQuotient π W) B]

local notation "A" n => PrincipalAdicQuotient π n
local notation "T" => principalTraceZero I (A W)

variable [Fintype V]

/-- Compact duality and its transposition restricted to the allowed
local classes. The tests include localization of y. Their simultaneous
annihilator must be the actual dual condition. -/
abbrev CompactPairing (Z : Conditions F) (dual : Submodule R B) :=
  ConePairing (A W) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ) Z B (dual : Set B)

variable [IsDomain R]

/-- The dual group may have nonzero short summands. The comparison of
Lemma 2.2 ensures that the full obstruction of the shorter problem
belongs to the range of the local changes. -/
theorem shorter_in_range (hπ : π ≠ 0) (i : I) (D : F.Problem m)
    (width : 2 ≤ W) (high : 2*W-1 ≤ m) (Z : Conditions F) (dual : Submodule R B)
    (pairing : CompactPairing Z dual) (killed : ∀ y ∈ dual, π ^ (W-1) • y = 0) :
    (D.shorten (a := m-W+1) (by omega) (by omega)).obstruction hπ i ∈
      (localBoundary F Z).range := by
  refine ConePairing.mem (A W) G T V L F.loc F.hloc (adjoint F.Q)
    (adjoint_continuous F.Q F.hQ) Z pairing _ ?_
  intro y hy
  apply D.pairs_zero hπ i width high pairing.pair pairing.balanced
  rw [← map_pow]
  change (algebraMap R (A W)) (π ^ (W-1)) • y = 0
  rw [IsScalarTower.algebraMap_smul, killed y hy]

#print axioms shorter_in_range
end NewProof.Selmer
