module

public import GlobalProof.FrobFamilyCorrection
public import GlobalProof.FrobFamilyTrivial

@[expose] public section


/-!
# Lemma 9.3 for all eigenvalue gaps in an interval

We separate the two uses of the gap in AuxTame. The lower bound s
controls the unramified action. The upper bound t gives correction at
depth 2t + w for every inertia parameter, including zero.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof NewProof.AuxTame Matrix LiftingAudit IsDiscreteValuationRing
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

open NewProof.Local IsLocalRing
variable {I R G : Type} [Fintype I] [DecidableEq I] [CommRing R]
    [Group G] [TopologicalSpace G]
    {φ τ : G} {π y : R} {s t w p q r : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalGroup G]
    [TopologicalSpace R] [IsTopologicalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (principalAdicIdeal π) R]
    {P : Subgroup G} [P.Normal]

theorem tame_family_interval (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R))
    (hx : ∀ a b, a ≠ b → (s:ℕ∞) ≤ addVal R ((x a : R) - (x b : R)) ∧
      addVal R ((x a : R) - (x b : R)) ≤ t)
    (hy : y ∈ maximalIdeal R) :
    ∃ (σ₀ : G →* GL I R)
      (F : Family π w (depth t w) (Fintype.card I ^ 2 - 1) σ₀),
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
  have low := lower_of_value (s:=s) hπ (x:=x) (fun a b hab => (hx a b hab).1)
  have up : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) ≤ t :=
    fun a b hab => (hx a b hab).2
  obtain ⟨σ,F,hF,hT,hdet,he⟩ := upper_primary_family (primary_quotient u) hπ hi hp hw h hd hr up hy
  refine ⟨σ.comp v,F.pull v vs vc hπ.ne_zero,hF,hT,?_,?_⟩
  · rintro _ ⟨σ',hσ',rfl⟩
    refine ⟨?_,fun g => (F.det σ' hσ' (v g)).trans (hdet (v g))⟩
    intro g hg
    have hm : v g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,hm,map_one]
  · rintro rfl r hl
    have gap := upper_of_value hπ up
    refine ⟨fun g => lower_trivial_action (primary_quotient u) hi low (hl.trans hs)
      (F.continuous σ F.center) hF hT (v g),?_⟩
    intro A B
    rw [← upper_unramified_image gap (pow_ne_zero t hπ.ne_zero) h (principalAdicMk π r)
      Ideal.Quotient.mk_surjective A B,← evaluation_iff (he r hl)]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,ha,hb⟩
      exact ⟨z.val,z.property,ha,hb⟩
    · rintro ⟨z,hz,ha,hb⟩
      exact ⟨z ∘ v,⟨⟨z,hz⟩,rfl⟩,ha,hb⟩

#print axioms tame_family_interval
end GlobalProof.FF.TameBounds
end
