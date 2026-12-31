module

public import NewProof.SelmerSite
public import NewProof.SelmerIntegrated

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cohomology input on the literal ramification quotients

The local conditions of the cardinality formulas and of compact
duality are constructed from the same integral charts. There is no
hypothesis comparing the Selmer groups on different supports.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 55000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]

namespace State
variable (s : F.State kind a₀)

/-- The local Tate pairings and the two adjacent cardinality
identities for an actual system of integral families. -/
structure Count where
  finiteT : ∀ j, Finite (s.source.T j).H1
  finiteY : ∀ j, Finite (s.source.Y j).H1
  tate : ∀ j v, Pairing R (s.source.LocalT s.atPlace s.continuous j v).H1
    (s.source.LocalY s.atPlace s.continuous j v).H1 RationalCircle
  adjoint : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
    (tate k v).pair x (((s.source.twisted finiteY).incAt s.atPlace s.continuous j k v).h1 y) =
    (tate j v).pair (((s.source.primal finiteT).redAt s.atPlace s.continuous k j v).h1 x) y
  lower : (s.families.lattices s.continuous finiteT).CardinalFormula
    (s.source.twisted finiteY) tate (A.W-1)
  upper : (s.families.lattices s.continuous finiteT).CardinalFormula
    (s.source.twisted finiteY) tate A.W

def global (sig : Signature S₀ kind) (c : s.Count) :
    s.source.Global s.atPlace s.continuous :=
  s.families.global s.continuous c.finiteT c.finiteY c.tate
    (s.signature sig) c.adjoint c.lower c.upper

def patch (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind) (c : s.Count) :
    A.Patch s.group L where
  S := s.S
  P := s.source
  loc := s.loc
  cont := s.cont
  data := s.global sig c
  frob := s.frobenius B

end State

/-- Standard global duality on every finite support with charts, with
finite Tate tests taken before the condition at any additional prime. -/
structure Cohomology (F : A.FixedSeed X S₀) (a₀ : ℕ) (B : X.Arithmetic S₀ F.data.seed.u)
    (sig : Signature S₀ kind) where
  count : ∀ s : F.State kind a₀, s.Count
  reciprocity : ∀ s : F.State kind a₀, (s.patch B sig (count s)).Reciprocity
  compact : ∀ s : F.State kind a₀, s.families.Duality (s.global sig (count s))

namespace Cohomology
variable {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)

abbrev patch (s : F.State kind a₀) := s.patch B sig (C.count s)

def realization (s : F.State kind a₀) : (C.patch s).Realization a₀ where
  families := s.families
  aligned := rfl
  duality := C.compact s
  reciprocity := C.reciprocity s

#print axioms realization
end Cohomology
end NewProof.Selmer.Triples.Setup.FixedSeed
