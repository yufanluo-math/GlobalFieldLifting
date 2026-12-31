module

public import NewProof.AuxTameFamily
public import NewProof.AuxTameTrivial
public import NewProof.LocalPull

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A common tame family, Lemma 9.3

The hypotheses ask only for the standard finite-quotient presentation
of tame inertia, and include its actual kernel. Every member factors
through the tame quotient. At unramified centres we give both the
action and the exact image of the cocycle lattice on the two elements.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local LiftingAudit IsLocalRing IsDiscreteValuationRing
variable {I R G : Type} [Fintype I] [DecidableEq I] [CommRing R]
    [Group G] [TopologicalSpace G]
    {φ τ : G} {π y : R} {s w p q r : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}

omit [Group G] [TopologicalSpace G] in
theorem evaluation_iff {Z : Submodule R (Cochain G I R)} {T : Submodule R (Cochain Bool I R)}
    (he : modCochain π r '' ((fun z => z ∘ gen φ τ) '' (Z : Set (Cochain G I R))) =
      modCochain π r '' (T : Set (Cochain Bool I R)))
    (A B : Matrix I I (PrincipalAdicQuotient π r)) :
    (∃ z ∈ Z, modCochain π r z φ = A ∧ modCochain π r z τ = B) ↔
      ∃ z ∈ T, readM π r (z false) = A ∧ readM π r (z true) = B := by
  constructor
  · rintro ⟨z,hz,rfl,rfl⟩
    have hu : modCochain π r (z ∘ gen φ τ) ∈ modCochain π r '' (T : Set (Cochain Bool I R)) :=
      he ▸ ⟨_,⟨_,hz,rfl⟩,rfl⟩
    obtain ⟨v,hv,hg⟩ := hu
    exact ⟨v,hv,congrFun hg false,congrFun hg true⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    have hu : modCochain π r z ∈ modCochain π r ''
        ((fun z => z ∘ gen φ τ) '' (Z : Set (Cochain G I R))) := by rw [he]; exact ⟨z,hz,rfl⟩
    obtain ⟨_,⟨v,hv,rfl⟩,hg⟩ := hu
    exact ⟨v,hv,congrFun hg false,congrFun hg true⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalGroup G]
    [TopologicalSpace R] [IsTopologicalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (principalAdicIdeal π) R]
    {P : Subgroup G} [P.Normal]

theorem tame_family (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R))
    (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s)
    (hy : y ∈ maximalIdeal R) :
    ∃ (σ₀ : G →* GL I R)
      (F : Family π w (depth s w) (Fintype.card I ^ 2 - 1) σ₀),
      σ₀ φ = X x ∧ σ₀ τ = Y h y ∧
      (∀ σ ∈ F.members, P ≤ σ.ker ∧ ∀ g, GeneralLinearGroup.det (σ g) = 1) ∧
      (y = 0 → ∀ r ≤ w,
        (∀ g (A : Matrix I I (PrincipalAdicQuotient π r)),
          (modRep π r σ₀ g).val * A * (modRep π r σ₀ g)⁻¹.val = A) ∧
        (∀ A B : Matrix I I (PrincipalAdicQuotient π r),
          (∃ z ∈ F.lattice.Z, modCochain π r z φ = A ∧ modCochain π r z τ = B) ↔
            A.trace = 0 ∧ (if Fintype.card I = 2 then A i i else A i i - A j j) = 0 ∧
            ∃ t : PrincipalAdicQuotient π r, B = t • Matrix.single i j (1 : PrincipalAdicQuotient π r))) := by
  let v := QuotientGroup.mk' P
  have vs : Function.Surjective v := QuotientGroup.mk'_surjective P
  have vc : Continuous v := (QuotientGroup.isQuotientMap_mk P).continuous
  obtain ⟨σ,F,hF,hT,hdet,he⟩ := primary_family (primary_quotient u) hπ hi hp hw h hd hr hx hy
  refine ⟨σ.comp v,F.pull v vs vc hπ.ne_zero,hF,hT,?_,?_⟩
  · rintro _ ⟨σ',hσ',rfl⟩
    refine ⟨?_,fun g => (F.det σ' hσ' (v g)).trans (hdet (v g))⟩
    intro g hg
    have hm : v g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hm,map_one]
  · rintro rfl r hl
    have gap := gap_of_addVal hπ hx
    refine ⟨fun g => trivial_action (primary_quotient u) hi gap (hl.trans hs)
      (F.continuous σ F.center) hF hT (v g),?_⟩
    intro A B
    rw [← unramified_image gap (pow_ne_zero s hπ.ne_zero) h (principalAdicMk π r)
      Ideal.Quotient.mk_surjective A B,← evaluation_iff (he r hl)]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,ha,hb⟩
      exact ⟨z.val,z.property,ha,hb⟩
    · rintro ⟨z,hz,ha,hb⟩
      exact ⟨z ∘ v,⟨⟨z,hz⟩,rfl⟩,ha,hb⟩

#print axioms tame_family
end NewProof.AuxTame
