module

public import NewProof.SelmerUniform
public import NewProof.SelmerPrime

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The two maps onto the common finite image

The determinant adjustment adapts the row rescaling argument of
`ResidualMatrixUnitDeterminantLift` to an arbitrary prescribed unit.
It does not require a multiplicative section on units.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

theorem lift_determinant {S : Type} [CommRing S] (f : R →+* S)
    (onto : Function.Surjective f) (unit : ∀ x, IsUnit (f x) → IsUnit x)
    (i : n) (A : GL n S) (d : Rˣ) (det : GeneralLinearGroup.det A = Units.map f d) :
    ∃ B : GL n R, GeneralLinearGroup.map f B = A ∧ GeneralLinearGroup.det B = d := by
  choose b hb using fun i j => onto (A.val i j)
  let B := Matrix.of b
  have eq : B.map f = A.val := Matrix.ext hb
  have df : f B.det = (GeneralLinearGroup.det A).val := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det eq
  have invert : IsUnit B.det := unit _ (df.symm ▸ (GeneralLinearGroup.det A).isUnit)
  let w := invert.unit
  have hw : w.val = B.det := invert.unit_spec
  let u := d * w⁻¹
  have small : f u.val = 1 := by
    have h : Units.map f.toMonoidHom w = GeneralLinearGroup.det A := Units.ext ((congrArg f hw).trans df)
    have e : Units.map f.toMonoidHom u = 1 := by
      unfold u
      rw [map_mul,map_inv,h,det]
      exact mul_inv_cancel _
    exact congrArg Units.val e
  let C := B.updateRow i (u.val • B i)
  have hdet : C.det = d.val := by
    unfold C
    rw [Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,← hw]
    change ((d*w⁻¹)*w).val = d.val
    rw [inv_mul_cancel_right]
  have hc : C.map f = A.val := by
    rw [← eq]
    ext j k
    change f ((B.updateRow i (u.val • B i)) j k) = f (B j k)
    by_cases e : j=i
    · subst j
      rw [Matrix.updateRow_self,Pi.smul_apply,smul_eq_mul,map_mul,small,one_mul]
    · rw [Matrix.updateRow_ne e]
  exact ⟨GeneralLinearGroup.mk'' C (by rw [hdet]; exact d.isUnit),Units.ext hc,Units.ext hdet⟩

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R} {N L : ℕ}

def small (hπ : Irreducible π) (pos : 0 < N) : Coeff π N →+* ResidueField R :=
  Ideal.Quotient.lift _ (residue R) (fun a ha => (residue_eq_zero_iff _).mpr (by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.pow_le_self pos.ne' ha))

lemma small_comp (hπ : Irreducible π) (pos : 0 < N) :
    (small hπ pos).comp (principalAdicMk π N) = residue R := rfl

lemma adic_units (hπ : Irreducible π) (pos : 0 < N) (x : R)
    (h : IsUnit (principalAdicMk π N x)) : IsUnit x := by
  apply notMem_maximalIdeal.mp
  rw [← residue_eq_zero_iff]
  exact (h.map (small hπ pos)).ne_zero

lemma small_matrix (hπ : Irreducible π) (pos : 0 < N) (A : GL n R) :
    GeneralLinearGroup.map (small hπ pos) (GeneralLinearGroup.map (principalAdicMk π N) A) =
      GeneralLinearGroup.map (residue R) A := by
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,small_comp]

variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  {D G : Type} [Group D] [Group G]

abbrev readUnit (p : ℕ) [Fact p.Prime] [Algebra ℤ_[p] R] (π : R) (L : ℕ) :
    ℤ_[p]ˣ →* (Coeff π L)ˣ :=
  Units.map ((principalAdicMk π L).comp (algebraMap ℤ_[p] R)).toMonoidHom

abbrev record (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (N L : ℕ) : ↥(group δ J) →* GL n (Coeff π N) × D × (Coeff π L)ˣ :=
  ((GeneralLinearGroup.map (principalAdicMk π N)).comp (mat δ J)).prod
    (((MonoidHom.fst D ℤ_[p]ˣ).comp ((MonoidHom.snd _ _).comp (group δ J).subtype)).prod
      ((readUnit p π L).comp (cyc δ J)))

abbrev Image (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (N L : ℕ) := (record δ J π N L).range

/-- A finite matrix with precisely the joint-kernel image needed here.
The residue map is the one induced by the coefficient quotient. -/
structure Seed (G : Type) [Group G] (δ : D →* Rˣ)
    (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)) (π : R) (N : ℕ) where
  irred : Irreducible π
  pos : 0 < N
  P : G →* GL n (Coeff π N)
  d : G →* D
  u : G →* ℤ_[p]ˣ
  det : ∀ g, GeneralLinearGroup.det (P g) = Units.map (principalAdicMk π N) (δ (d g))
  joint : J = (((GeneralLinearGroup.map (small irred pos)).comp P).prod (d.prod u)).range
  full : ∀ A : GL n (Coeff π N), GeneralLinearGroup.map (small irred pos) A = 1 →
    GeneralLinearGroup.det A = 1 → ∃ g, P g = A ∧ d g = 1 ∧ u g = 1

namespace Seed
variable {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  (P : Seed G δ J π N)

abbrev read (L : ℕ) := P.P.prod (P.d.prod ((readUnit p π L).comp P.u))

omit [Algebra ℤ_[p] R] in
lemma lifts (i : n) (g : G) :
    ∃ a : ↥(group δ J), GeneralLinearGroup.map (principalAdicMk π N) a.val.1 = P.P g ∧
      a.val.2 = (P.d g,P.u g) := by
  obtain ⟨B,hB,hdet⟩ := lift_determinant (principalAdicMk π N) Ideal.Quotient.mk_surjective
    (adic_units P.irred P.pos) i (P.P g) (δ (P.d g)) (P.det g)
  have eq := small_matrix P.irred P.pos B
  rw [hB] at eq
  refine ⟨⟨(B,P.d g,P.u g), ?_⟩,hB,rfl⟩
  apply (mem_compactMatrixPullback _ _ _ _).mpr
  refine ⟨?_,hdet⟩
  change (GeneralLinearGroup.map (residue R) B, P.d g, P.u g) ∈ J
  apply P.joint.ge
  rw [← eq]
  exact ⟨g,rfl⟩

omit [Algebra ℤ_[p] R] in
lemma realizes (a : ↥(group δ J)) :
    ∃ g, P.P g = GeneralLinearGroup.map (principalAdicMk π N) a.val.1 ∧
      (P.d g,P.u g) = a.val.2 := by
  obtain ⟨hJ,hd⟩ := (mem_compactMatrixPullback _ _ _ _).mp a.property
  obtain ⟨g,hg⟩ := P.joint.le hJ
  have hg₁ : GeneralLinearGroup.map (small P.irred P.pos) (P.P g) =
      GeneralLinearGroup.map (residue R) a.val.1 := congrArg Prod.fst hg
  have hg₂ : (P.d g,P.u g) = a.val.2 := congrArg Prod.snd hg
  let B := GeneralLinearGroup.map (principalAdicMk π N) a.val.1
  have same : GeneralLinearGroup.map (small P.irred P.pos) (B * (P.P g)⁻¹) = 1 := by
    rw [map_mul,map_inv,hg₁,small_matrix,mul_inv_cancel]
  have det : GeneralLinearGroup.det (B * (P.P g)⁻¹) = 1 := by
    have e : GeneralLinearGroup.det a.val.1 = δ (P.d g) := by
      rw [hd]
      exact congrArg δ (congrArg Prod.fst hg₂).symm
    rw [map_mul,map_inv,P.det]
    unfold B
    rw [GeneralLinearGroup.map_det,e]
    exact mul_inv_cancel _
  obtain ⟨h,hP,hd',hu⟩ := P.full _ same det
  refine ⟨h*g,?_,?_⟩
  · rw [map_mul,hP,inv_mul_cancel_right]
  · rw [map_mul,map_mul,hd',hu,one_mul,one_mul,hg₂]

lemma range_eq (i : n) (L : ℕ) : (P.read L).range = Image δ J π N L := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,h₁,h₂⟩ := P.lifts i g
    refine ⟨a,Prod.ext h₁ ?_⟩
    change (a.val.2.1, readUnit p π L a.val.2.2) = (P.d g, readUnit p π L (P.u g))
    rw [h₂]
  · rintro ⟨a,rfl⟩
    obtain ⟨g,h₁,h₂⟩ := P.realizes a
    refine ⟨g,Prod.ext h₁ ?_⟩
    change (P.d g, readUnit p π L (P.u g)) = (a.val.2.1, readUnit p π L a.val.2.2)
    rw [← h₂]

def left (i : n) (L : ℕ) : G →* ↥(Image δ J π N L) :=
  (P.read L).codRestrict _ (fun g => (P.range_eq i L) ▸ (show P.read L g ∈ (P.read L).range from ⟨g,rfl⟩))

lemma left_onto (i : n) (L : ℕ) : Function.Surjective (P.left i L) := by
  rintro ⟨x,hx⟩
  rw [← P.range_eq i L] at hx
  obtain ⟨g,rfl⟩ := hx
  exact ⟨g,rfl⟩

end Seed

#print axioms lift_determinant
#print axioms Seed.range_eq
#print axioms Seed.left_onto
end NewProof.Selmer.Triples
