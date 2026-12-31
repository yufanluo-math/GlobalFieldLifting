module

public import NewProof.AuxTame
public import NewProof.LocalNormalizedOrientation
public import NewProof.LocalShiftedPrimary
public import NewProof.SelmerPrimaryTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The tame family of Lemma 9.3 on actual local absolute Galois groups.
The orientation can be fixed simultaneously at every place. The chosen
centre is the unique continuous tame representation with this pair. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing AuxTame

variable {I G R : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G]
  [CommRing R] [TopologicalSpace R] {π y : R} {p q w s : ℕ}
  {i j : I} {x : I → Rˣ} {φ τ : G} {P : Subgroup G}

def TameOutput (P : Subgroup G) (φ τ : G) (π : R) (w s : ℕ) (h : i ≠ j)
    (x : I → Rˣ) (y : R) (σ₀ : G →* GL I R) : Prop :=
  ∃ F : Family π w (depth s w) (Fintype.card I ^ 2 - 1) σ₀,
    σ₀ φ = X x ∧ σ₀ τ = Y h y ∧
    (∀ σ ∈ F.members, P ≤ σ.ker ∧ ∀ g, GeneralLinearGroup.det (σ g) = 1) ∧
    (y = 0 → ∀ r ≤ w,
      (∀ g (A : Matrix I I (PrincipalAdicQuotient π r)),
        (modRep π r σ₀ g).val * A * (modRep π r σ₀ g)⁻¹.val = A) ∧
      (∀ A B : Matrix I I (PrincipalAdicQuotient π r),
        (∃ z ∈ F.lattice.Z, modCochain π r z φ = A ∧ modCochain π r z τ = B) ↔
          A.trace = 0 ∧ (if Fintype.card I = 2 then A i i else A i i - A j j) = 0 ∧
          ∃ t : PrincipalAdicQuotient π r, B = t • Matrix.single i j (1 : PrincipalAdicQuotient π r)))

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalGroup G]
    [IsTopologicalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (principalAdicIdeal π) R]

theorem PrimaryTame.given [P.Normal] (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R))
    (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s)
    (hy : y ∈ IsLocalRing.maximalIdeal R) (σ : G →* GL I R) (hc : Continuous σ) (hk : P ≤ σ.ker)
    (hf : σ φ = X x) (ht : σ τ = Y h y) :
    TameOutput P φ τ π w s h x y σ := by
  obtain ⟨σ₀,F,hf₀,ht₀,hF,hu⟩ := tame_family u hπ hi hp hw hs h hd hr hx hy
  have he : σ = σ₀ := by
    apply DFunLike.ext
    intro g
    apply Mixed.unit_ext (principalAdicIdeal π)
    intro r
    let f := GeneralLinearGroup.map (principalAdicMk π r) (n := I)
    have h₁ : P ≤ (modRep π r σ).ker := by
      intro a ha
      change f (σ a) = 1
      rw [MonoidHom.mem_ker.mp (hk ha),map_one]
    have h₂ : P ≤ (modRep π r σ₀).ker := by
      intro a ha
      change f (σ₀ a) = 1
      rw [MonoidHom.mem_ker.mp ((hF _ F.center).1 ha),map_one]
    exact DFunLike.congr_fun (u.unique _ _ (lc_modRep hi r hc)
      (lc_modRep hi r (F.continuous _ F.center)) h₁ h₂
      (congrArg f (hf.trans hf₀.symm)) (congrArg f (ht.trans ht₀.symm))) g
  rw [he]
  exact ⟨F,hf₀,ht₀,hF,hu⟩

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [Fact p.Prime] {M : Orientation K}

omit [Fact p.Prime] in
theorem Orientation.lemma_9_3 (D : M.Presentations p) (hW : ∀ v h j, (D v h j).W.Normal)
    (v : FinPlace K) (hv : ¬ Above p v) (a : FinEmbedding Ω v) (z : ℤ)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (placeNorm (.inl v) : R) * (x j : R))
    (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s)
    (hy : y ∈ IsLocalRing.maximalIdeal R) :
    ∃ σ₀ : FinGroup v →* GL I R, TameOutput (Selmer.Primary.kernel (D v hv (origin v a)) p)
      (M.frob v a z) (M.tame v a) π w s h x y σ₀ := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let B := D v hv (origin v a)
  let : (Selmer.Primary.kernel B p).Normal :=
    Selmer.Primary.normal B (by unfold finInertia; infer_instance) (hW v hv _) p
  have u : Unramified (finInertia v) (M.φ v) := by
    simpa only [frob,zpow_zero,mul_one] using M.unramified v a 0
  exact tame_family ((Selmer.Primary.tame B u p).shifted z) hπ hi hp hw hs h hd hr hx hy

theorem lemma_9_3 (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R) :
    ∃ (M : Orientation K) (D : M.Presentations p),
      ∀ (v : FinPlace K) (hv : ¬ Above p v) (a : FinEmbedding (AlgebraicClosure K) v) (z : ℤ)
        (w s : ℕ), 0 < w → w ≤ s → ∀ {i j : I} (h : i ≠ j) (x : I → Rˣ) (y : R),
      (∏ k, x k = 1) → (x i : R) = (placeNorm (.inl v) : R) * (x j : R) →
      (∀ b c, b ≠ c → addVal R ((x b : R) - (x c : R)) = s) → y ∈ IsLocalRing.maximalIdeal R →
      ∃ σ₀ : FinGroup v →* GL I R, TameOutput (Selmer.Primary.kernel (D v hv (origin v a)) p)
        (M.frob v a z) (M.tame v a) π w s h x y σ₀ := by
  obtain ⟨ζ,hζ,hc⟩ := compatible_primitive K p
  obtain ⟨M,D,hW,_⟩ := normalized_orientation p ζ hζ hc
  refine ⟨M,D,?_⟩
  intro v hv a z w s hw hs i j h x y hd hr hx hy
  exact M.lemma_9_3 D hW v hv a z hπ hi hp hw hs h hd hr hx hy

#print axioms PrimaryTame.given
#print axioms Orientation.lemma_9_3
#print axioms lemma_9_3

end NewProof.Local
