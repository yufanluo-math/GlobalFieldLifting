module

public import NewProof.SelmerGlobal
public import NewProof.SelmerSelect

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Selmer data on one finite support

Local embeddings are provisionally chosen at all places. Only those
in the support occur in the Selmer conditions and reciprocity sum.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]

/-- An arithmetic choice of local conditions and pairings. -/
structure Patch (A : Setup δ J π i c) (G : Type) [Group G] [TopologicalSpace G]
    {Place : Type} (L : Place → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] where
  S : Finset Place
  P : A.Source G
  loc : ∀ v, L v →* G
  cont : ∀ v, Continuous (loc v)
  data : P.Global (L := fun v : S => L v)
    (fun v : S => loc v) (fun v => cont v)
  frob : P.Frobenius S loc

namespace Patch
variable (M : A.Patch G L)

abbrev X := M.data.X A.W
abbrev Y := M.data.Y A.W
abbrev cond (v : M.S) := M.data.cond A.W v
abbrev pairing (v : M.S) := M.data.tate A.W v
abbrev traceRes (v : Place) := (M.P.T A.W).res (M.loc v) (M.cont v)
abbrev dualRes (v : Place) := (M.P.Y A.W).res (M.loc v) (M.cont v)
abbrev Selected := M.P.Selection M.S M.loc M.frob M.X M.Y

lemma mem_X (x : (M.P.T A.W).H1) : x ∈ M.X ↔ ∀ v : M.S, M.traceRes v x ∈ M.cond v := Iff.rfl

lemma mem_Y (y : (M.P.Y A.W).H1) :
    y ∈ M.Y ↔ ∀ v : M.S, M.dualRes v y ∈ perp (M.pairing v) (M.cond v) := Iff.rfl

/-- Global reciprocity on the two unrestricted H¹ groups. -/
def Reciprocity : Prop :=
  ∀ x : (M.P.T A.W).H1, ∀ y : (M.P.Y A.W).H1,
    ∑ v : M.S, (M.pairing v).pair (M.traceRes v x) (M.dualRes v y) = 0

variable [Finite D] [CharP (ResidueField R) p]

theorem select (live : ¬ ∀ y ∈ M.Y, π ^ (A.W-1) • y = 0) : Nonempty M.Selected := by
  have : Finite (M.P.T A.W).H1 := M.data.finiteT A.W
  have : Finite (M.P.Y A.W).H1 := M.data.finiteY A.W
  obtain ⟨x,hx,wx,y,hy,wy⟩ := simultaneous_classes π (A.W - 1) M.data.κ
    M.X M.Y M.data.balance live
  exact M.P.select M.S M.loc M.frob M.X M.Y x hx wx y hy wy

#print axioms select
end Patch
end NewProof.Selmer.Triples.Setup
