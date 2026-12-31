module

public import NewProof.LocalCycle
public import NewProof.LocalAt
public import NewProof.LocalPull
public import NewProof.MixedTargets

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transport to a decomposition subgroup and to the finite targets
used in §8. This keeps the actual lift, hence also its chosen chart,
up to the displayed isomorphism of the source groups. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing LiftingAudit Graded
variable {R G H ι P B : Type} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι] {X : Sites G P B} {b : B}
  {v : H →* G} {A : G →* GL ι (ResidueField R)} {δ : G →* Rˣ} {U : H →* GL ι R}

/-- The source isomorphism, computed using the prescribed local embedding. -/
def identify (v : H →* G) (hv : Function.Injective v) {D : Subgroup G}
    (he : v.range = D) : H ≃* D :=
  let k := v.codRestrict D (fun g => show v g ∈ D from he ▸ (show v g ∈ v.range from ⟨g,rfl⟩))
  MulEquiv.ofBijective k ⟨fun _ _ e => hv (congrArg Subtype.val e),
    fun x => by
      obtain ⟨g,hg⟩ := show x.val ∈ v.range from he.symm ▸ x.property
      exact ⟨g,Subtype.ext hg⟩⟩

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem identify_apply (hv : Function.Injective v) {D : Subgroup G}
    (he : v.range = D) (g : H) : (identify v hv he g).val = v g := rfl

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem identify_symm_apply (hv : Function.Injective v) {D : Subgroup G}
    (he : v.range = D) (g : D) : v ((identify v hv he).symm g) = g.val :=
  congrArg Subtype.val ((identify v hv he).apply_symm_apply g)

theorem continuous_identify_symm [CompactSpace H] [T2Space G] (hv : Function.Injective v)
    (hc : Continuous v) {D : Subgroup G} (he : v.range = D) :
    Continuous (identify v hv he).symm := by
  have h : Continuous (identify v hv he).toEquiv := hc.subtype_mk _
  exact h.homeoOfEquivCompactToT2.symm.continuous

theorem LiftAt.identify [CompactSpace H] [T2Space G] (h : LiftAt A δ v U)
    (hv : Function.Injective v) (hc : Continuous v) {D : Subgroup G} (he : v.range = D) :
    LiftAt A δ D.subtype (U.comp (Local.identify v hv he).symm.toMonoidHom) := by
  have h' := h.pull (Local.identify v hv he).symm.toMonoidHom (continuous_identify_symm hv hc he)
  have e : v.comp (Local.identify v hv he).symm.toMonoidHom = D.subtype :=
    MonoidHom.ext fun g => identify_symm_apply hv he g
  rwa [e] at h'

omit [IsLocalRing R] in
def Family.identify [CompactSpace H] [T2Space G] [IsDomain R] {π : R} {w d t : ℕ}
    (F : Family π w d t U) (hπ : π ≠ 0)
    (hv : Function.Injective v) (hc : Continuous v) {D : Subgroup G} (he : v.range = D) :
    Family π w d t (U.comp (Local.identify v hv he).symm.toMonoidHom) :=
  F.pull _ (Local.identify v hv he).symm.surjective (continuous_identify_symm hv hc he) hπ

omit [TopologicalSpace G] [TopologicalSpace R] in
theorem detSource_supported {S : Finset P}
    (hA : X.Supported S A) {χ : G →* ℤˣ} (hχ : X.Supported S χ) :
    X.Supported S (detSource A χ) := by
  intro b hb g hg
  exact Prod.ext ((congrArg GeneralLinearGroup.det (hA b hb g hg)).trans (map_one _)) (hχ b hb g hg)

abbrev first (A : G →* GL ι (ResidueField R)) : G →* GL ι (trunc (maximalIdeal R) 1) :=
  (GeneralLinearGroup.map (Ideal.Quotient.factor
    (show maximalIdeal R ≤ maximalIdeal R ^ 1 from (pow_one _).symm.le))).comp A

omit [TopologicalSpace G] [TopologicalSpace R] in
theorem first_reduces (g : G) :
    GeneralLinearGroup.map (res (maximalIdeal R) (le_refl 1)) (first A g) = A g := by
  apply GeneralLinearGroup.ext
  intro i j
  change res (maximalIdeal R) (le_refl 1)
    (Ideal.Quotient.factor (show maximalIdeal R ≤ maximalIdeal R ^ 1 from (pow_one _).symm.le) ((A g).val i j)) = _
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective ((A g).val i j)
  rw [← hx]
  rfl

section DVR
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsDomain R] [IsDiscreteValuationRing R]
  {A : G →* GL ι (ResidueField R)} {δ : G →* Rˣ} {U : H →* GL ι R}
omit [TopologicalSpace G] in
theorem LiftAt.locallyConstant
    (h : LiftAt A δ v U) (hi : IsAdic (maximalIdeal R)) (n : ℕ) :
    IsLocallyConstant (fun g => GeneralLinearGroup.map (proj (maximalIdeal R) n) (U g)) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  rw [he] at hi ⊢
  exact lc_modRep hi n h.continuous

theorem LiftAt.localLift
    {D : Subgroup G} {σ : D →* GL ι R} (h : LiftAt A δ D.subtype σ)
    (hi : IsAdic (maximalIdeal R)) : Mixed.LocalLift D (first A) δ σ := by
  refine ⟨fun g => ⟨?_,h.det g⟩,h.locallyConstant hi⟩
  change _ = GeneralLinearGroup.map (Ideal.Quotient.factor
    (show maximalIdeal R ≤ maximalIdeal R ^ 1 from (pow_one _).symm.le)) (A (D.subtype g))
  rw [← h.red]
  rfl

theorem LiftAt.oldTarget
    {σ : X.decomp b →* GL ι R} (h : LiftAt A δ (X.decomp b).subtype σ)
    (hi : IsAdic (maximalIdeal R)) (a : ℕ) : Mixed.OldTarget X b (first A) δ a σ := by
  have h' := h.localLift hi
  exact ⟨h.det,h'.2,1,(gamma _ _).one_mem,fun g => by
    rw [one_mul,inv_one,mul_one]; exact (h'.1 g).1.symm⟩

end DVR
#print axioms LiftAt.identify
#print axioms Family.identify
#print axioms LiftAt.oldTarget

end NewProof.Local
