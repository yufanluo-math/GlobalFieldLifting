module

public import NewProof.SelmerSourceSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Greenberg–Wiles on the two systems used in selection

At each support the inputs refer to actual groups of classes.
The two cardinal identities and the local ranks imply the balance
including the contribution of the infinite places.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  [Finite (ResidueField R)] (P : A.Source G)
  {V : Type} [Fintype V] {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))

abbrev LocalT (j : ℕ) (v : V) := (P.T j).restrict (loc v) (hloc v)
abbrev LocalY (j : ℕ) (v : V) := (P.Y j).restrict (loc v) (hloc v)

/-- Data at a single support. The two numerical identities are the
product formulas on the displayed Selmer groups at W and W−1. -/
structure Global where
  finiteT : ∀ j, Finite (P.T j).H1
  finiteY : ∀ j, Finite (P.Y j).H1
  Z : (P.primal finiteT).Lattices loc hloc
  free : ∀ v, Module.Free R (Z.base v)
  finite : ∀ v, Module.Finite R (Z.base v)
  kind : V → PlaceKind
  signature : PlaceKind.signature kind
  rank : ∀ v, Module.finrank R (Z.base v) = (kind v).rank (Fintype.card n ^ 2 - 1)
  tate : ∀ j v, Pairing R (P.LocalT loc hloc j v).H1 (P.LocalY loc hloc j v).H1 RationalCircle
  adjoint : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
    (tate k v).pair x (((P.twisted finiteY).incAt loc hloc j k v).h1 y) =
    (tate j v).pair (((P.primal finiteT).redAt loc hloc k j v).h1 x) y
  lower : Z.CardinalFormula (P.twisted finiteY) tate (A.W-1)
  upper : Z.CardinalFormula (P.twisted finiteY) tate A.W

namespace Global
variable {P loc hloc} (M : P.Global loc hloc)

abbrev cond (j : ℕ) (v : V) : Submodule R (P.LocalT loc hloc j v).H1 :=
  M.Z.conditions.image j v

abbrev X (j : ℕ) : Submodule R (P.T j).H1 := M.Z.conditions.primal j

abbrev Y (j : ℕ) : Submodule R (P.Y j).H1 :=
  M.Z.conditions.dual (P.twisted M.finiteY) M.tate j

abbrev κ := PlaceKind.kappa M.kind (Fintype.card n ^ 2 - 1)

theorem balance : len R (layer π (A.W-1) (M.X A.W)) =
    len R (layer π (A.W-1) (M.Y A.W)) + M.κ := by
  have hfree := M.free
  have hfinite := M.finite
  exact M.Z.balance (P.twisted M.finiteY) M.tate A.target.irred M.kind M.signature _
    M.rank M.adjoint (fun j _ _ => trace_len i A.target.irred j)
    M.lower M.upper P.stable.1 P.stable.2

#print axioms balance
end Global
end NewProof.Selmer.Triples.Setup.Source
