module

public import NewProof.SelmerCompactDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Passage from ordinary compact PT to the matrix cone

The quotient and its boundary are computed on the same additive
cochains after restricting scalars along R → R/πʲ. In particular an
equivariant identification of coefficients suffices for the full
transpose statement on every local cocycle tuple.
-/
noncomputable section
namespace NewProof.Selmer.Standard
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 56000
variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (T D : Action R G)
open ContinuousRingLowDegree ContinuousCompactObstruction
variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] [Fintype V]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}
  (inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle)

open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window

variable (e : FiniteDual T D ε j) (t : LocalPairings loc hloc T D)
  (formula : ∀ v, CupFormula (T := atLocal loc hloc T v) (D := atLocal loc hloc D v)
    (fun a b => e.e.pair a b) (inv v) (t v))
  (pt : CompactTheorem loc hloc inv R ε)
  {n : Type} [Fintype n] [DecidableEq n] {π : R}
  (Q : G →* GL n (Coeff π j)) (hQ : IsLocallyConstant Q)
  (E : T.M ≃ₗ[R] principalTraceZero n (Coeff π j))
  (he : ∀ g x, E (T.act g x) = adjoint Q g (E x))

local notation "U" => onMatrices Q hQ

include e formula pt in
theorem toMatrix :
    Nonempty (CompactLaw loc hloc T D Q hQ t E he) := by
  let e' : FiniteDual U D ε j := changeDual e U E he
  let : TopologicalSpace (U).M := ⊥
  let : DiscreteTopology (U).M := ⟨rfl⟩
  have hU : Continuous (fun x : G × (U).M => (U).act x.1 x.2) := adjoint_continuous Q hQ
  obtain ⟨B⟩ := pt U D j e' hU
  refine ⟨⟨B.pair,B.balanced,B.perfect.2,?_⟩⟩
  intro z y
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
  let x : ∀ v, compactZ1 loc hloc U hU v := fun v => (z v).val
  apply iff_of_eq
  apply congrArg (fun a : RationalCircle => a = 0)
  refine (B.transpose x y).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (formula v ((bridge loc hloc T Q hQ E he v).cycles.symm (z v).val)
    (D.resZ (loc v) (hloc v) y)).symm

#print axioms toMatrix
end NewProof.Selmer.Standard
