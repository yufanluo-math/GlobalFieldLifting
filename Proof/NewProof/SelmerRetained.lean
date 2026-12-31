module

public import NewProof.SelmerEnlargement

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Orthogonality away from the added prime

Retained conditions are specified by their primal submodules and the
compatibility of Tate pairings. Orthogonality of inflated classes and
the comparison of the two global conditions at the old places follow.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.Patch.Enlargement
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type} [DecidableEq Place]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : A.Patch G L} {N : A.Patch H L} {s : M.Selected}
  (U : Enlargement s N)

/-- At each retained place the primal local condition is unchanged. -/
structure Retains : Prop where
  image : ∀ v : M.S, (M.cond v).map (U.traceMap v) = N.cond (U.old v)
  pairing : ∀ (v : M.S) x y,
    (N.pairing (U.old v)).pair (U.traceMap v x) (U.dualMap v y) =
      (M.pairing v).pair x y

def keep : Submodule R (N.P.Y A.W).H1 := selmer (fun v : M.S => N.dualRes v)
  (fun v => perp (N.pairing (U.old v)) (N.cond (U.old v)))

lemma keep_iff (y : (N.P.Y A.W).H1) : y ∈ U.keep ↔ ∀ v : M.S,
    N.dualRes v y ∈ perp (N.pairing (U.old v)) (N.cond (U.old v)) := Iff.rfl

lemma old_eq (h : U.Retains) : M.Y = U.keep.comap U.D'.infl := by
  ext y
  rw [M.mem_Y,Submodule.mem_comap,U.keep_iff]
  apply forall_congr'
  intro v
  rw [U.dual_square]
  exact transport_perp _ _ _ _ _ _ (h.image v) (h.pairing v) _

lemma new_iff (y : (N.P.Y A.W).H1) : y ∈ N.Y ↔
    y ∈ U.keep ∧ N.dualRes s.v y ∈ perp (N.pairing U.new) (N.cond U.new) := by
  rw [N.mem_Y,U.keep_iff]
  constructor
  · intro h
    exact ⟨fun v => h (U.old v),h U.new⟩
  · rintro ⟨h,h'⟩ v
    by_cases eq : v = U.new
    · subst v
      exact h'
    obtain ⟨w,rfl⟩ := U.others v eq
    exact h w

lemma orthogonal (h : U.Retains) (reciprocity : N.Reciprocity)
    (x : (M.P.T A.W).H1) (hx : x ∈ M.X) (y : (N.P.Y A.W).H1) (hy : y ∈ N.Y) :
    (N.pairing U.new).pair (N.traceRes s.v (U.T.infl x)) (N.dualRes s.v y) = 0 := by
  let sum (v : N.S) := (N.pairing v).pair (N.traceRes v (U.T.infl x)) (N.dualRes v y)
  apply reciprocity_at_one sum U.new (reciprocity _ _)
  intro v hv
  obtain ⟨w,rfl⟩ := U.others v hv
  apply ((N.mem_Y y).mp hy (U.old w))
  change N.traceRes w (U.T.infl x) ∈ N.cond (U.old w)
  rw [U.trace_square,← h.image]
  exact ⟨_,(M.mem_X x).mp hx w,rfl⟩

#print axioms old_eq
#print axioms new_iff
#print axioms orthogonal
end NewProof.Selmer.Triples.Setup.Patch.Enlargement
