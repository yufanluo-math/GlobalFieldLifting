module

public import NewProof.SelmerRetained
public import NewProof.SelmerLines

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The local tests in the selected frame

The transported primal subgroup is the direct product of the kernel
of alpha with the displayed inertia line. Local pairings at this prime
are expressed in the Frobenius and tame coordinates. All data at the
other primes are carried along by the original local maps.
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

/-- Local conditions and coordinate expression of Tate pairing at
the extra prime. -/
structure AtAdded where
  tate : TamePairing (rootLine π A.W A.target.distinct s.frame)
    (beta π A.W A.target.distinct s.frame)
  image : (N.cond U.new).map U.tc =
    atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame)
  coordinates : ∀ x y, tate.tate.pair (U.tc x) (U.dc y) = (N.pairing U.new).pair x y

lemma fresh_eq (B : U.AtAdded) : N.Y =
    U.keep ⊓ (perp B.tate.tate
      (atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame))).comap
      U.dualEval := by
  ext y
  erw [U.new_iff,Submodule.mem_inf,Submodule.mem_comap,← U.dc_res y]
  exact and_congr_right' (transport_perp _ _ _ _ _ _ B.image B.coordinates _)

lemma paired_zero (B : U.AtAdded) (retain : U.Retains) (recip : N.Reciprocity)
    (x : (M.P.T A.W).H1) (hx : x ∈ M.X) (y : (N.P.Y A.W).H1) (hy : y ∈ N.Y) :
    B.tate.tate.pair (primalEval (s := s) x,0) (U.dualEval y) = 0 := by
  erw [← U.tc_infl x,← U.dc_res y,B.coordinates]
  exact U.orthogonal retain recip x hx y hy

variable [CharP (ResidueField R) p]

/-- Lemma 10.6 on the two actual Selmer groups for a selected
prime. The stronger additive inequality records that natural
subtraction cannot mask an out-of-range loss. -/
theorem lemma_10_6 (B : U.AtAdded) (retain : U.Retains) (recip : N.Reciprocity) :
    PrimeExtension π A.W A.C (TLayer n R π A.W) RationalCircle M.X M.Y N.Y ∧
    len R N.Y ≤ len R M.Y - (A.W - s.u - s.w) ∧
    len R M.Y - (A.W - s.u - s.w) < len R M.Y ∧
    len R N.Y + (A.W - s.u - s.w) ≤ len R M.Y := by
  have : Finite (Coeff π A.W) := finite_coeff A.target.irred _
  have : Finite (TLayer n R π A.W) := (M.P.primal M.data.finiteT).finite A.W
  have : Finite (N.P.Y A.W).H1 := N.data.finiteY A.W
  exact U.D'.comparison U.I (N.loc s.v U.φ) U.frob s.trivialD
    (alpha π A.W i c s.frame) B.tate M.X M.Y N.Y U.keep (primalEval (s := s))
    A.target.irred A.length (Source.equal_order i π A.W) (alphaSection π A.W A.target.distinct s.frame)
    (alpha_section A.target.distinct s.frame π A.W)
    (killed_by_residue_power A.target.irred (N.P.y_killed A.W))
    (U.old_eq retain) (U.fresh_eq B) (U.paired_zero B retain recip)
    s.hu s.hw s.imageT s.imageD

#print axioms lemma_10_6
#print axioms fresh_eq
#print axioms paired_zero
end NewProof.Selmer.Triples.Setup.Patch.Enlargement
