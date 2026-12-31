module

public import NewProof.SelmerTransport
public import NewProof.SelmerExpansion
public import NewProof.SelmerPatch

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The quotient and local maps at an enlarged support

The original seed is retained on the enlarged quotient. At the
selected prime, a local Frobenius maps to the chosen representative.
Embeddings at the old places are kept. At the new place only conjugacy
with the provisional embedding is needed.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Patch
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

structure Enlargement (s : M.Selected) (N : A.Patch H L) where
  support : N.S = insert s.v M.S
  E : M.P.Expansion N.P
  retained : ∀ v : M.S, ∀ z, E.q (N.loc v z) = M.loc v z
  conjugate : ∀ z, ∃ g : G, E.q (N.loc s.v z) = g * M.loc s.v z * g⁻¹
  φ : L s.v
  frob : E.q (N.loc s.v φ) = s.φ
  τ : L s.v
  I : Inflation.Tame E.q p
  tau : N.loc s.v τ = I.τ

namespace Enlargement
variable (U : Enlargement s N)

def old (v : M.S) : N.S := ⟨v,by rw [U.support]; exact Finset.mem_insert_of_mem v.property⟩

def new : N.S := ⟨s.v,by rw [U.support]; exact Finset.mem_insert_self _ _⟩

lemma others (w : N.S) (h : w ≠ U.new) : ∃ v, U.old v = w := by
  have hv : w.val ∈ insert s.v M.S := (congrArg (fun S => w.val ∈ S) U.support).mp w.property
  rw [Finset.mem_insert] at hv
  exact ⟨⟨w,hv.resolve_left (fun e => h (Subtype.ext e))⟩,rfl⟩

abbrev T := U.E.primal A.W
abbrev D' := U.E.dual A.W

abbrev traceMap (v : M.S) := (U.T.localMap (M.loc v) (N.loc v)
  (M.cont v) (N.cont v) (U.retained v)).h1

abbrev dualMap (v : M.S) := (U.D'.localMap (M.loc v) (N.loc v)
  (M.cont v) (N.cont v) (U.retained v)).h1

lemma trace_square (v : M.S) (x : (M.P.T A.W).H1) :
    N.traceRes v (U.T.infl x) = U.traceMap v (M.traceRes v x) :=
  U.T.local_square (M.loc v) (N.loc v) (M.cont v) (N.cont v) (U.retained v) x

lemma dual_square (v : M.S) (y : (M.P.Y A.W).H1) :
    N.dualRes v (U.D'.infl y) = U.dualMap v (M.dualRes v y) :=
  U.D'.local_square (M.loc v) (N.loc v) (M.cont v) (N.cont v) (U.retained v) y

private lemma conj_trivial {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (V : Action R G) (g h : G) (one : ∀ x, V.act h x = x) (x : V.M) :
    V.act (g*h*g⁻¹) x = x := by
  rw [map_mul,map_mul,map_inv]
  change V.act g (V.act h ((V.act g).symm x)) = x
  rw [one,LinearEquiv.apply_symm_apply]

include U in
lemma trivial_T (j : ℕ) (hj : j ≤ 2*A.W-1) (z : L s.v) (x : (N.P.T j).M) :
    (N.P.T j).act (N.loc s.v z) x = x := by
  apply U.E.trivial_primal
  obtain ⟨g,hg⟩ := U.conjugate z
  rw [hg]
  exact conj_trivial _ g _ (s.localT j hj z)

include U in
lemma trivial_D (j : ℕ) (hj : j ≤ 2*A.W-1) (z : L s.v) (x : (N.P.Y j).M) :
    (N.P.Y j).act (N.loc s.v z) x = x := by
  apply U.E.trivial_dual
  obtain ⟨g,hg⟩ := U.conjugate z
  rw [hg]
  exact conj_trivial _ g _ (s.localD j hj z)

omit [Finite (ResidueField R)] [IsTopologicalRing R] [DiscreteTopology D] in
lemma high (A : Setup δ J π i c) : A.W ≤ 2*A.W-1 := by
  have := A.target.width
  omega

abbrev tc := (N.P.T A.W).coordinates (N.loc s.v) (N.cont s.v) U.φ U.τ
    (U.trivial_T A.W (high A) U.φ) (U.trivial_T A.W (high A) U.τ)

abbrev dc := (N.P.Y A.W).coordinates (N.loc s.v) (N.cont s.v) U.φ U.τ
    (U.trivial_D A.W (high A) U.φ) (U.trivial_D A.W (high A) U.τ)

abbrev primalEval := (M.P.T A.W).eval s.φ s.trivialT

abbrev dualEval := U.D'.localization U.I (N.loc s.v U.φ) U.frob s.trivialD

lemma tc_infl (x : (M.P.T A.W).H1) :
    U.tc (N.traceRes s.v (U.T.infl x)) = (primalEval (s := s) x,0) := by
  have ht : U.T.q (N.loc s.v U.τ) = 1 := by
    rw [U.tau]
    exact U.D'.inertia_le U.I U.I.mem
  exact U.T.coordinates_infl _ (N.cont s.v) U.φ U.τ s.trivialT
    (U.trivial_T A.W (high A) U.φ) (U.trivial_T A.W (high A) U.τ) U.frob ht x

lemma dc_res (y : (N.P.Y A.W).H1) :
    U.dc (N.dualRes s.v y) = U.dualEval y := by
  obtain ⟨f,rfl⟩ := (N.P.Y A.W).d.range.mkQ_surjective y
  change (f.val (N.loc s.v U.φ),f.val (N.loc s.v U.τ)) = (f.val (N.loc s.v U.φ),f.val U.I.τ)
  rw [U.tau]

#print axioms tc_infl
#print axioms dc_res
end Enlargement
end NewProof.Selmer.Triples.Setup.Patch
