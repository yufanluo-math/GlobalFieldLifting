module

public import NewProof.SelmerSetup
public import NewProof.SelmerPT

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Actual systems at each support

The support may change. In each global group the primal and dual
systems are the two power quotient lattices inflated along its joint
quotient. Only finite H¹ is required on this group.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 7000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  [Finite (ResidueField R)] (P : A.Source G)

omit [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_free (i : n) : Module.Free R (principalTraceZero n R) :=
  Module.Free.of_equiv (integralTraceZeroCoordinateEquiv i).symm

omit [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_finite (i : n) : Module.Finite R (principalTraceZero n R) :=
  Module.Finite.of_surjective _ (integralTraceZeroCoordinateEquiv i).symm.surjective

omit [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_rank (i : n) : Module.finrank R (principalTraceZero n R) = Fintype.card n ^ 2 - 1 := by
  rw [(integralTraceZeroCoordinateEquiv i).finrank_eq,Module.finrank_pi]
  change Fintype.card {x : n × n // ¬ x = (i,i)} = _
  rw [Fintype.card_subtype_compl (fun x : n × n => x = (i,i)), Fintype.card_subtype_eq,
    Fintype.card_prod, sq]

omit [Finite (ResidueField R)] [TopologicalSpace R] [IsTopologicalRing R] in
lemma trace_len (i : n) (hπ : Irreducible π) (j : ℕ) :
    len R (TLayer n R π j) = j * (Fintype.card n ^ 2 - 1) := by
  have : Module.Free R (principalTraceZero n R) := trace_free i
  have : Module.Finite R (principalTraceZero n R) := trace_finite i
  rw [len_free_layer (principalTraceZero n R) hπ,trace_rank i]

omit [TopologicalSpace R] [IsTopologicalRing R] in
lemma finite_small (hπ : Irreducible π) : Finite (R ⧸ Ideal.span {π}) := by
  rw [← hπ.maximalIdeal_eq]
  exact inferInstanceAs (Finite (ResidueField R))

def primal (fin : ∀ j, Finite (P.T j).H1) : System G π A.W := by
  have : Module.Free R (principalTraceZero n R) := trace_free i
  have : Module.Finite R (principalTraceZero n R) := trace_finite i
  have := finite_small A.target.irred
  exact A.adj.system (integralTraceZeroCoordinateEquiv i) P.hq A.target.irred.ne_zero fin

def twisted (fin : ∀ j, Finite (P.Y j).H1) : System G π A.W := by
  have : Module.Free R (DualLattice n R) := Module.Free.of_equiv (dualEquiv i)
  have : Module.Finite R (DualLattice n R) := Module.Finite.of_surjective _ (dualEquiv i).surjective
  have := finite_small A.target.irred
  exact A.car.system (dualEquiv i).symm P.hq A.target.irred.ne_zero fin

/-- An equivalence of the underlying finite modules used only for
counting characters in the unramified calculation. -/
def equal_order (i : n) (π : R) (j : ℕ) : DLayer n R π j ≃ TLayer n R π j :=
  ((latticeEquiv (dualEquiv i).symm π j).trans
    (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j).symm).toEquiv

#print axioms trace_len
#print axioms primal
#print axioms twisted
end NewProof.Selmer.Triples.Setup.Source
