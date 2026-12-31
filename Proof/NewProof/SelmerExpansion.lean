module

public import NewProof.SelmerSelect
public import NewProof.SelmerComparison

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Enlargements preserving the fixed joint representation

The map at the added prime may use any prolongation realizing the
selected element. At retained places the old embeddings are used
through the quotient. The two inflations are constructed here.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit IsLocalRing Topology
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {H : Type} [Group H] [TopologicalSpace H] (P : A.Source G) (P' : A.Source H)

/-- The two seed triples agree as functions on the larger group. -/
structure Expansion where
  q : H →* G
  quot : IsQuotientMap (q : H → G)
  matrix : ∀ h, P.seed.P (q h) = P'.seed.P h
  determinant : ∀ h, P.seed.d (q h) = P'.seed.d h
  cyclotomic : ∀ h, P.seed.u (q h) = P'.seed.u h

namespace Expansion
variable {P P'} (M : P.Expansion P')

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma joint (g : H) : P.q (M.q g) = P'.q g := by
  apply Subtype.ext
  change (P.seed.P (M.q g), P.seed.d (M.q g), readUnit p π A.L (P.seed.u (M.q g))) =
    (P'.seed.P g, P'.seed.d g, readUnit p π A.L (P'.seed.u g))
  rw [M.matrix,M.determinant,M.cyclotomic]

def primal (j : ℕ) : Inflation (P.T j) (P'.T j) where
  q := M.q
  quotientMap := M.quot
  coeff := LinearEquiv.refl R (TLayer n R π j)
  equiv g x := by
    change A.adj.act (integralTraceZeroCoordinateEquiv i) j (P.q (M.q g)) x =
      A.adj.act (integralTraceZeroCoordinateEquiv i) j (P'.q g) x
    rw [M.joint]

def dual (j : ℕ) : Inflation (P.Y j) (P'.Y j) where
  q := M.q
  quotientMap := M.quot
  coeff := LinearEquiv.refl R (DLayer n R π j)
  equiv g x := by
    change A.car.act (dualEquiv i).symm j (P.q (M.q g)) x =
      A.car.act (dualEquiv i).symm j (P'.q g) x
    rw [M.joint]

lemma trivial_primal (j : ℕ) (g : H) (triv : ∀ x, (P.T j).act (M.q g) x = x)
    (x : (P'.T j).M) : (P'.T j).act g x = x :=
  (M.primal j).frob_trivial g (g := M.q g) rfl triv x

lemma trivial_dual (j : ℕ) (g : H) (triv : ∀ x, (P.Y j).act (M.q g) x = x)
    (x : (P'.Y j).M) : (P'.Y j).act g x = x :=
  (M.dual j).frob_trivial g (g := M.q g) rfl triv x

#print axioms primal
#print axioms dual
end Expansion
end NewProof.Selmer.Triples.Setup.Source
