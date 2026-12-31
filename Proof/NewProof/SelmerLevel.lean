module

public import NewProof.SelmerImage
public import NewProof.SelmerWideSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finiteness and local constancy of the two recorded quotient maps. -/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing

variable {R n D G : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {π : R} {N L : ℕ}
  {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Group D] [Group G]
  (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))

abbrev right (π : R) (N L : ℕ) : ↥(group δ J) →* ↥(Image δ J π N L) :=
  (record δ J π N L).rangeRestrict

lemma right_onto (π : R) (N L : ℕ) : Function.Surjective (right δ J π N L) :=
  MonoidHom.rangeRestrict_surjective _

lemma finite_coeff [Finite (ResidueField R)] (hπ : Irreducible π) (k : ℕ) :
    Finite (Coeff π k) := by
  have : Finite (R ⧸ Ideal.span {π}) := by
    rw [← hπ.maximalIdeal_eq]
    exact inferInstanceAs (Finite (ResidueField R))
  exact Ideal.finite_quotient_pow (Submodule.fg_span_singleton π) k

lemma finite_image [Finite D] [Finite (ResidueField R)] (hπ : Irreducible π) (N L : ℕ) :
    Finite ↥(Image δ J π N L) := by
  have := finite_coeff hπ N
  have := finite_coeff hπ L
  infer_instance

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma unit_lc (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] (ha : IsAdic (Ideal.span {π} : Ideal R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (L : ℕ) :
    IsLocallyConstant (readUnit p π L : ℤ_[p]ˣ → (Coeff π L)ˣ) := by
  have : DiscreteTopology (Coeff π L) :=
    QuotientAddGroup.discreteTopology (N := ((Ideal.span {π})^L).toAddSubgroup)
      ((isAdic_iff.mp ha).1 L)
  have mk : Continuous (principalAdicMk π L) :=
    QuotientAddGroup.continuous_mk (N := ((Ideal.span {π})^L).toAddSubgroup)
  exact (IsLocallyConstant.iff_continuous _).mpr (Units.continuous_map (mk.comp hp))

lemma right_lc (ha : IsAdic (Ideal.span {π} : Ideal R))
    (hp : Continuous (algebraMap ℤ_[p] R)) (N L : ℕ) :
    IsLocallyConstant (right δ J π N L : ↥(group δ J) → _) := by
  have : DiscreteTopology (Coeff π N) :=
    QuotientAddGroup.discreteTopology (N := ((Ideal.span {π})^N).toAddSubgroup)
      ((isAdic_iff.mp ha).1 N)
  have mk : Continuous (principalAdicMk π N) :=
    QuotientAddGroup.continuous_mk (N := ((Ideal.span {π})^N).toAddSubgroup)
  have M := (IsLocallyConstant.iff_continuous _).mpr
    (mk.generalLinearGroup_map.comp (mat_continuous δ J))
  have D' : IsLocallyConstant (fun g : ↥(group δ J) => g.val.2.1) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_subtype_val.snd.fst
  have U := (unit_lc p ha hp L).comp_continuous (cyc_continuous δ J)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [M.eventually_eq g,D'.eventually_eq g,U.eventually_eq g] with a hM hD hU
  exact Subtype.ext (Prod.ext hM (Prod.ext hD hU))

variable {δ J} [TopologicalSpace G] (P : Seed G δ J π N)

lemma Seed.left_lc (ha : IsAdic (Ideal.span {π} : Ideal R))
    (hp : Continuous (algebraMap ℤ_[p] R))
    (hP : IsLocallyConstant (P.P : G → GL n (Coeff π N)))
    (hd : Continuous P.d) (hu : Continuous P.u) (i : n) (L : ℕ) :
    IsLocallyConstant (P.left i L : G → _) := by
  have hD := (IsLocallyConstant.iff_continuous _).mpr hd
  have hU := (unit_lc p ha hp L).comp_continuous hu
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [hP.eventually_eq g,hD.eventually_eq g,hU.eventually_eq g] with a hx hy hz
  exact Subtype.ext (Prod.ext hx (Prod.ext hy hz))

#print axioms right_onto
#print axioms finite_image
#print axioms right_lc
#print axioms Seed.left_lc
end NewProof.Selmer.Triples
