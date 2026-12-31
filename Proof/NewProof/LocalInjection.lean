module

public import NewProof.LocalArithmetic
public import GroundTheory.ProfiniteCohomology.GlobalClassFormation.LocalLimits.ApplyCompletionEmbeddingOfLocalDecompHomEqOne

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Injectivity of the chosen local-to-global maps. The finite place
argument uses the Krasner estimate of GroundTheory and adapts the
scaling calculation of ApplyCompletionEmbeddingOfLocalDecompHomEqOne,
lines 132–143 and 159–185, to an arbitrary number field. -/
noncomputable section
namespace NewProof.Local
open NumberField Polynomial IsDedekindDomain GroundTheory.Global
open GroundTheory.ProfCoh IntermediateField

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {v : FinPlace K}

abbrev adicNontrivial :
    NontriviallyNormedField (v.adicCompletion K) where
  __ := (inferInstance : NormedField (v.adicCompletion K))
  non_trivial := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
    have h := normalizedAbv_of_irreducible v hϖ
    rw [normalizedAbv_apply] at h
    refine ⟨(ϖ : v.adicCompletion K)⁻¹, ?_⟩
    rw [norm_inv, h, inv_inv]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

attribute [local instance] adicNontrivial

theorem minpoly_scale {c : v.adicCompletion K} (hc : c ≠ 0)
    (α : AlgebraicClosure (v.adicCompletion K)) :
    minpoly (v.adicCompletion K) (algebraMap _ _ c * α) =
      scaleRoots (minpoly (v.adicCompletion K) α) c := by
  have hint : ∀ x : AlgebraicClosure (v.adicCompletion K), IsIntegral (v.adicCompletion K) x :=
    fun x ↦ Algebra.IsIntegral.isIntegral x
  have hdvd : ∀ (d : v.adicCompletion K) (x : AlgebraicClosure (v.adicCompletion K)),
      minpoly (v.adicCompletion K) (algebraMap _ _ d * x) ∣
        scaleRoots (minpoly (v.adicCompletion K) x) d :=
    fun d x ↦ minpoly.dvd _ _ (scaleRoots_aeval_eq_zero (minpoly.aeval _ x))
  have hmon : ∀ (d : v.adicCompletion K) (x : AlgebraicClosure (v.adicCompletion K)),
      (scaleRoots (minpoly (v.adicCompletion K) x) d).Monic :=
    fun d x ↦ (monic_scaleRoots_iff d).2 (minpoly.monic (hint x))
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hint _)) (hmon c α) (hdvd c α) ?_).symm
  rw [natDegree_scaleRoots]
  have h2 := natDegree_le_of_dvd (hdvd c⁻¹ (algebraMap _ _ c * α)) (hmon _ _).ne_zero
  rwa [natDegree_scaleRoots, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h2

omit [NumberField K] in
theorem in_embedding_of_root {F : Type} [Field F] [Algebra K F] (j : Ω →ₐ[K] F)
    {g : K[X]} (hg : g ≠ 0) {β : F} (hβ : aeval β g = 0) : ∃ r : Ω, j r = β := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have hs : (g.map (algebraMap K Ω)).Splits := IsAlgClosed.splits _
  have hne : g.map (algebraMap K Ω) ≠ 0 := Polynomial.map_ne_zero hg
  have hroot : ((g.map (algebraMap K Ω)).map (j : Ω →+* F)).IsRoot β := by
    rw [Polynomial.map_map, AlgHom.comp_algebraMap, IsRoot.def, eval_map, ← aeval_def]
    exact hβ
  exact hs.mem_range_of_isRoot hne hroot

theorem agree_in_adjoin {L C : Type} [Field L] [Field C] [Algebra L C]
    (f g : C ≃ₐ[L] C) {β : C} (h : f β = g β) (x : C)
    (hx : x ∈ L⟮β⟯) : f x = g x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl : y = β := hy; exact h
  | algebraMap c => rw [f.commutes,g.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]

theorem atFin_injective (i : FinEmbedding Ω v) : Function.Injective (atFin i) := by
  let L := v.adicCompletion K
  let : CharZero L := Algebra.charZero_of_charZero K _
  intro σ τ h
  have agree (r : Ω) : σ (i r) = τ (i r) := by
    rw [← decompHom_apply,← decompHom_apply]
    exact congrArg (fun u : Gal(Ω/K) => i (u r)) h
  apply AlgEquiv.ext
  intro α
  have hint : ∀ x : AlgebraicClosure L, IsIntegral L x := fun x => Algebra.IsIntegral.isIntegral x
  obtain ⟨M, hM, haM⟩ := exists_norm_coeff_le (minpoly L α)
  obtain ⟨c,hc,hcM⟩ := NormedField.exists_norm_lt L (show 0 < M⁻¹ by positivity)
  have hc' := norm_pos_iff.mp hc
  have hfc := norm_coeff_scaleRoots_le_one (minpoly.monic (hint α)) hM haM hcM.le
  rw [← minpoly_scale (v := v) hc' α] at hfc
  obtain ⟨g,hg,β,hβ,α',hα',hadj⟩ := exists_adjoin_eq_of_dense
    (HeightOneSpectrum.denseRange_algebraMap K v) (minpoly.monic (hint _))
    (minpoly.irreducible (hint _)) (minpoly.irreducible (hint _)).separable hfc
    (minpoly.natDegree_pos (hint _)) (AlgebraicClosure L)
  obtain ⟨θ,hθ⟩ := minpoly.exists_algEquiv_of_root (hint _).isAlgebraic hα'
  have hθβ : aeval (θ β) g = 0 := by
    change aeval ((θ.restrictScalars K).toAlgHom β) g = _
    rw [aeval_algHom_apply,hβ,map_zero]
  obtain ⟨r,hr⟩ := in_embedding_of_root i hg.ne_zero hθβ
  have hβ' : (σ*θ) β = (τ*θ) β := by rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,← hr,agree]
  have he := agree_in_adjoin (σ*θ) (τ*θ) hβ' α'
    (by rw [← hadj]; exact mem_adjoin_simple_self _ _)
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hθ,map_mul,map_mul,σ.commutes,τ.commutes] at he
  exact mul_left_cancel₀ (map_ne_zero_iff _ (algebraMap L (AlgebraicClosure L)).injective |>.mpr hc') he

theorem atInf_injective {w : InfinitePlace K} (i : InfEmbedding Ω w) :
    Function.Injective (atInf i) := by
  intro σ τ h
  rcases w.isReal_or_isComplex with hr | hc
  · let F := w.Completion
    let C := AlgebraicClosure F
    let : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed,inferInstance⟩
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hr
    let c := IsAlgClosure.equivOfEquiv C ℂ e
    let z := c.symm Complex.I
    have hz : z ^ 2 = -1 := by
      apply c.injective
      rw [map_pow,map_neg,map_one,show c z = Complex.I from c.apply_symm_apply _,Complex.I_sq]
    have hp : (X^2 + 1 : K[X]) ≠ 0 := by
      intro he
      have := congrArg (fun p : K[X] => p.eval 0) he
      simp at this
    have hroot : aeval z (X^2 + 1 : K[X]) = 0 := by
      rw [map_add,map_pow,aeval_X,map_one,hz,neg_add_cancel]
    obtain ⟨r,hr⟩ := in_embedding_of_root i hp hroot
    have he : σ z = τ z := by
      rw [← hr,← decompHom_apply,← decompHom_apply]
      exact congrArg (fun u : Gal(Ω/K) => i (u r)) h
    apply AlgEquiv.ext
    intro x
    have hx : x = algebraMap F C (e.symm (c x).re) + algebraMap F C (e.symm (c x).im) * z := by
      apply c.injective
      have he' (a : ℝ) : c (algebraMap F C (e.symm a)) = (a : ℂ) := by
        rw [show c (algebraMap F C (e.symm a)) = algebraMap ℝ ℂ (e (e.symm a))
          from IsAlgClosure.equivOfEquiv_algebraMap C ℂ e _, e.apply_symm_apply]
        rfl
      rw [map_add,map_mul,he',he',show c z = Complex.I from c.apply_symm_apply _]
      exact (Complex.re_add_im _).symm
    rw [hx,map_add,map_add,map_mul,map_mul,σ.commutes,σ.commutes,τ.commutes,τ.commutes,he]
  · exact (Nat.card_eq_one_iff_unique.mp ((closure_degree w).2 hc)).1.elim σ τ

#print axioms atFin_injective
#print axioms atInf_injective

end NewProof.Local
