module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerCompact
public import NewProof.GradedImage
public import CompactArithmeticJointGenerators

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The compact group of triples of Section 10

D is the finite image of the determinant character with its map to
the integral units. The last coordinate is the p-adic cyclotomic unit.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing Diagonal
variable {R D n : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Group D] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime] {π : R}

abbrev detChar (p : ℕ) [Fact p.Prime] (δ : D →* Rˣ) : D × ℤ_[p]ˣ →* Rˣ :=
  δ.comp (MonoidHom.fst D ℤ_[p]ˣ)

abbrev group (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)) :=
  compactMatrixPullback (residue R) (detChar p δ) J

variable (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))

abbrev mat : ↥(group δ J) →* GL n R :=
  (MonoidHom.fst _ _).comp (group δ J).subtype

abbrev cyc : ↥(group δ J) →* ℤ_[p]ˣ :=
  (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (group δ J).subtype)

def core (hπ : Irreducible π) : ↥(principalSL (n := n) π) →* ↥(group δ J) where
  toFun x := ⟨(x.val,1),by
    apply (mem_compactMatrixPullback _ _ _ _).mpr
    have red := x.property.1
    rw [Graded.principal_eq_ker (q := residue R) (by
      rw [ker_residue,hπ.maximalIdeal_eq])] at red
    change GeneralLinearGroup.map (residue R) x.val = 1 at red
    change (GeneralLinearGroup.map (residue R) x.val,1) ∈ J ∧
      GeneralLinearGroup.det x.val = detChar p δ 1
    rw [red,map_one]
    exact ⟨J.one_mem,x.property.2⟩⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext (Prod.ext rfl (one_mul _).symm)

lemma normal (hπ : Irreducible π) (x : ↥(principalSL (n := n) π)) (g : ↥(group δ J)) :
    ∃ y, core δ J hπ x * g = g * core δ J hπ y := by
  let a := mat δ J g
  let y : ↥(principalSL (n := n) π) :=
    ⟨a⁻¹ * x.val * a,(principalSL_normal π).conj_mem' x.val x.property a⟩
  refine ⟨y,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change x.val * a = a * (a⁻¹ * x.val * a)
    rw [← mul_assoc, mul_inv_cancel_left]
  · change 1 * g.val.2 = g.val.2 * 1
    rw [one_mul,mul_one]

variable [TopologicalSpace R] [TopologicalSpace D]

lemma core_continuous (hπ : Irreducible π) : Continuous (core δ J hπ) :=
  continuous_induced_rng.mpr (continuous_subtype_val.prodMk continuous_const)

lemma mat_continuous : Continuous (mat δ J) := continuous_subtype_val.fst
lemma cyc_continuous : Continuous (cyc δ J) := continuous_subtype_val.snd.snd

variable [IsTopologicalRing R] [DiscreteTopology D] [Finite D]

/-- The joint image can be given by the three original maps on any
compact source such as the absolute Galois group. -/
theorem compact [CompactSpace R] [T2Space R] (ha : IsAdic (maximalIdeal R))
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (P : G →* GL n (ResidueField R)) (d : G →* D) (u : G →* ℤ_[p]ˣ)
    (hP : IsLocallyConstant (P : G → GL n (ResidueField R)))
    (hd : Continuous d) (hu : Continuous u) (eq : J = (P.prod (d.prod u)).range) :
    CompactSpace ↥(group δ J) := by
  let _ : TopologicalSpace (ResidueField R) :=
    inferInstanceAs (TopologicalSpace (R ⧸ maximalIdeal R))
  let _ : DiscreteTopology (ResidueField R) :=
    QuotientAddGroup.discreteTopology (N := (maximalIdeal R).toAddSubgroup)
      (by simpa using (isAdic_iff.mp ha).1 1)
  have red : Continuous (residue R) :=
    QuotientAddGroup.continuous_mk (N := (maximalIdeal R).toAddSubgroup)
  have closed : IsClosed (J : Set (GL n (ResidueField R) × D × ℤ_[p]ˣ)) := by
    rw [eq]
    exact (isCompact_range (hP.continuous.prodMk (hd.prodMk hu))).isClosed
  have hδ : Continuous (detChar p δ) :=
    (continuous_of_discreteTopology : Continuous δ).comp continuous_fst
  exact isCompact_iff_compactSpace.mp
    (compactMatrixPullback_isCompact _ _ _ red.generalLinearGroup_map hδ closed)

variable [Finite (ResidueField R)] [CharP (ResidueField R) p] [CharZero R]

theorem generators (ha : IsAdic (maximalIdeal R)) (i : n) :
    ∃ s : Finset ↥(group δ J), (Subgroup.closure (s : Set ↥(group δ J))).topologicalClosure = ⊤ := by
  have hp : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hm : (p : R) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,map_natCast,CharP.cast_eq_zero]
  let I : Ideal R := Ideal.span {(p : R)}
  have le : I^2 ≤ maximalIdeal R :=
    (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  let q := Ideal.Quotient.lift (I^2) (residue R) (fun a h => (residue_eq_zero_iff a).mpr (le h))
  apply compactArithmeticJoint_exists_finite_topological_generators p J (residue R)
    (detChar p δ) hp hm ha i q rfl
  intro x hx
  have fst : x.1 = 1 := congrArg Prod.fst (show cyclotomicJointLevel p x = 1 from hx)
  change δ x.1 = 1
  rw [fst,map_one]

#print axioms normal
#print axioms compact
#print axioms generators
end NewProof.Selmer.Triples
