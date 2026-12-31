module

public import NewProof.SelmerLarger
public import NewProof.SelmerDirectTate
public import NewProof.SelmerCupMap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local duality at the retained and new places

One local invariant map for each place and prolongation gives
the equality of the retained pairings. At a new place the
zero-parameter calculation is combined with precisely the same
cup-product formula and the canonical evaluation pairing.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing Patch.Enlargement
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 60000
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
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)

abbrev traceAt (s : F.State kind a₀) (v : Place) := (s.source.T A.W).restrict (s.loc v) (s.cont v)
abbrev dualAt (s : F.State kind a₀) (v : Place) := (s.source.Y A.W).restrict (s.loc v) (s.cont v)

/-- The invariant is used only on cocycles. Its extension to other
functions is immaterial. It can depend on the choice of prolongation. -/
structure Tate where
  inv : ∀ v, Γ → (L v → L v → Coeff π A.W) → RationalCircle
  cup : ∀ (s : F.State kind a₀) (v : s.S),
    CupFormula (T := traceAt s v) (D := dualAt s v) (fun x y => evaluation (V := principalTraceZero n R) π A.W x y)
      (inv v (s.frame v)) ((C.patch s).pairing v)
  perfect : ∀ (s : F.State kind a₀) (v : s.S),
    Function.Injective ((C.patch s).pairing v).pair.flip
  unramified : ∀ (s : F.State kind a₀) (v : s.S), v.val ∉ S₀ →
    UnramifiedCup (T := traceAt s v) (D := dualAt s v) (X.inertia v) ((C.patch s).pairing v)

variable (t : C.Tate) (s : F.State kind a₀) (r : (C.patch s).Selected)
  [CompactSpace Γ]
  (hv : r.v ∉ S₀) (V : F.Chart kind a₀ r.v)
  (eq : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ)

include t in
theorem retain : (C.enlarge s r hv V eq).Retains := by
  let U := C.enlarge s r hv V eq
  refine ⟨C.unchanged s r hv V eq,?_⟩
  intro v x y
  have cp : CupFormula (T := traceAt (s.insertChart V) v) (D := dualAt (s.insertChart V) v)
      (fun x y => evaluation (V := principalTraceZero n R) π A.W x y) (t.inv v (s.frame v)) ((C.patch (s.insertChart V)).pairing (U.old v)) := by
    rw [← s.old_frame V v.property]
    exact t.cup (s.insertChart V) (U.old v)
  exact CupFormula.map (t.cup s v) cp
    (U.T.localMap _ _ (s.cont v) ((s.insertChart V).cont v) (U.retained v))
    (U.D'.localMap _ _ (s.cont v) ((s.insertChart V).cont v) (U.retained v))
    (fun _ _ => rfl) x y

variable [CharP (ResidueField R) p]

def newLocal : (C.enlarge s r hv V eq).LocalInput where
  kernel := (B.model r.v hv).P
  prime := (B.model r.v hv).prime
  tame := (B.model r.v hv).tame
  duality := by
    let s' := s.insertChart V
    let U := C.enlarge s r hv V eq
    have : Finite (traceAt s' r.v).M := (s'.source.primal (C.count s').finiteT).finite A.W
    have : Finite (dualAt s' r.v).M := (s'.source.twisted (C.count s').finiteY).finite A.W
    exact (B.model r.v hv).local_duality (T := traceAt s' r.v) (D := dualAt s' r.v)
      (Fact.out : p.Prime) A.target.irred (norm_one r) (rootPair π A.W A.target.distinct r.frame)
      (t.cup s' U.new) (root_adjoint π A.W A.target.distinct r.frame)
      (U.trivial_T A.W (high A)) (U.trivial_D A.W (high A))
      (s'.source.t_killed A.W) (s'.source.y_killed A.W)
      (t.perfect s' U.new) (t.unramified s' U.new hv)

#print axioms retain
#print axioms newLocal
end NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
