module

public import GlobalProof.FrobFamilyTame
public import GlobalProof.FrobFamilyBounds
public import GlobalProof.PrimeData
public import NewProof.LocalAuxGiven

@[expose] public section


/-!
# The full interval in Lemma 9.3 on actual local groups

The output is the same TameOutput as in LocalAuxGiven with the
correction depth evaluated at the upper end of the interval.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof NewProof.AuxTame Matrix LiftingAudit IsDiscreteValuationRing
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

open NewProof.Local IsLocalRing
variable {I G R : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G]
  [CommRing R] [TopologicalSpace R] {π y : R} {p q w s : ℕ}
  {i j : I} {x : I → Rˣ} {φ τ : G} {P : Subgroup G}

variable [IsDomain R] [IsDiscreteValuationRing R] [IsTopologicalGroup G]
    [IsTopologicalRing R] [Finite (ResidueField R)]
    [IsAdicComplete (principalAdicIdeal π) R]


/-- The coefficient ring in the application has characteristic zero.
The actual interval theorem uses the given finite bounds directly. -/
theorem lemma_9_3 [P.Normal] (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i:R) = (q:R) * (x j:R)) (hx : Separated s x) (hy : y ∈ IsLocalRing.maximalIdeal R) :
    ∃ σ : G →* GL I R,
      TameOutput P φ τ π w (s + maxGap R (Fintype.card I)) h x y σ :=
  tame_family_interval (t:=s + maxGap R (Fintype.card I)) u hπ hi hp hw hs h hd hr hx hy

theorem lemma_9_3_given [P.Normal] (u : PrimaryTame P φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R))
    (hx : Separated s x)
    (hy : y ∈ IsLocalRing.maximalIdeal R) (σ : G →* GL I R) (hc : Continuous σ) (hk : P ≤ σ.ker)
    (hf : σ φ = X x) (ht : σ τ = Y h y) :
    TameOutput P φ τ π w (s + maxGap R (Fintype.card I)) h x y σ := by
  obtain ⟨σ₀,F,hf₀,ht₀,hF,hu⟩ := lemma_9_3 u hπ hi hp hw hs h hd hr hx hy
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


theorem lemma_9_3_curve {K : Type} [Field K] (M : Frame K) (b : Branch K)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i:R) = (norm b.1.v:R) * (x j:R))
    (hx : Separated s x) (hy : y ∈ IsLocalRing.maximalIdeal R) :
    ∃ σ : D b.1 →* GL I R, TameOutput (Selmer.Primary.kernel (M.tame b.1) p)
      (M.shiftFrob b.1 b.2) (M.τ b.1) π w (s + maxGap R (Fintype.card I)) h x y σ := by
  let : CompactSpace (D b.1) := decomposition_compact K b.1.w
  let B := M.tame b.1
  let : (Selmer.Primary.kernel B p).Normal :=
    Selmer.Primary.normal B (I_normal _) (M.wildNormal b.1) p
  exact lemma_9_3 ((Selmer.Primary.tame B (M.degree b.1) p).shifted b.2)
    hπ hi hp hw hs h hd hr hx hy

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    [Fact p.Prime] {M : Orientation K}

omit [Fact p.Prime] in
theorem number_prime (D : M.Presentations p) (hW : ∀ v h j, (D v h j).W.Normal)
    (v : FinPlace K) (hv : ¬ Above p v) (a : FinEmbedding Ω v) (z : ℤ)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R)
    (hw : 0 < w) (hs : w ≤ s) (h : i ≠ j) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (placeNorm (.inl v) : R) * (x j : R))
    (hx : Separated s x)
    (hy : y ∈ IsLocalRing.maximalIdeal R) :
    ∃ σ₀ : FinGroup v →* GL I R, TameOutput (Selmer.Primary.kernel (D v hv (origin v a)) p)
      (M.frob v a z) (M.tame v a) π w (s + maxGap R (Fintype.card I)) h x y σ₀ := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let B := D v hv (origin v a)
  let : (Selmer.Primary.kernel B p).Normal :=
    Selmer.Primary.normal B (by unfold finInertia; infer_instance) (hW v hv _) p
  have u : NewProof.Local.Unramified (finInertia v) (M.φ v) := by
    simpa only [Orientation.frob,zpow_zero,mul_one] using M.unramified v a 0
  exact lemma_9_3 ((Selmer.Primary.tame B u p).shifted z) hπ hi hp hw hs h hd hr hx hy

theorem lemma_9_3_number (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ IsLocalRing.maximalIdeal R) :
    ∃ (M : Orientation K) (D : M.Presentations p),
      ∀ (v : FinPlace K) (hv : ¬ Above p v) (a : FinEmbedding (AlgebraicClosure K) v) (z : ℤ)
        (w s : ℕ), 0 < w → w ≤ s → ∀ {i j : I} (h : i ≠ j) (x : I → Rˣ) (y : R),
      (∏ k, x k = 1) → (x i : R) = (placeNorm (.inl v) : R) * (x j : R) →
      Separated s x → y ∈ IsLocalRing.maximalIdeal R →
      ∃ σ₀ : FinGroup v →* GL I R, TameOutput (Selmer.Primary.kernel (D v hv (origin v a)) p)
        (M.frob v a z) (M.tame v a) π w (s + maxGap R (Fintype.card I)) h x y σ₀ := by
  obtain ⟨ζ,hζ,hc⟩ := compatible_primitive K p
  obtain ⟨M,D,hW,_⟩ := normalized_orientation p ζ hζ hc
  refine ⟨M,D,?_⟩
  intro v hv a z w s hw hs i j h x y hd hr hx hy
  exact number_prime D hW v hv a z hπ hi hp hw hs h hd hr hx hy

#print axioms lemma_9_3
#print axioms lemma_9_3_given
#print axioms lemma_9_3_curve
#print axioms lemma_9_3_number
end GlobalProof.FF.TameBounds
end
