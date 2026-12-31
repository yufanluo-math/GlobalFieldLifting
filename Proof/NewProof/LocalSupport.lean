module

public import NewProof.LocalCombined
public import NewProof.LocalNativePrime
public import NativeDegreeEmbeddingTransport

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A locally constant representation has finite ramification at
the stated chosen embeddings. The argument passes through the finite
Galois fixed field of its literal kernel and the usual ideal ramification
indices; no support assumption on the resulting character is needed. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.ProfCoh
open GroundTheory.LocalField LiftingAudit Native

set_option maxSynthPendingDepth 3
set_option quotPrecheck false
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {H : Type} [Group H]

theorem unramified_independent (v : FinPlace K) (i j : FinEmbedding Ω v)
    (A : Gal(Ω/K) →* H) (hi : finInertia v ≤ (A.comp (atFin i)).ker) :
    finInertia v ≤ (A.comp (atFin j)).ker := by
  obtain ⟨σ,rfl⟩ := exists_eq_comp_of_normal i j
  intro g hg
  have he : A (decompHom (v.adicCompletion K) i g) = 1 := hi hg
  change A (decompHom (v.adicCompletion K) _ g) = 1
  rw [decompHom_comp, map_mul, map_mul, map_inv, he, mul_one, inv_mul_cancel]

theorem ramification_independent (i j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (A : Gal(Ω/K) →* H) : ramification i A = ramification j A := by
  ext v
  exact not_congr ⟨unramified_independent v (i v) (j v) A, unramified_independent v (j v) (i v) A⟩

section Native
variable (v : FinPlace K)

local notation "F" => v.adicCompletion K
local notation "C" => AlgebraicClosure F
local notation "C₀" => SeparableClosure F
local instance : Algebra K C₀ :=
  IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F C₀ :=
  IntermediateField.isScalarTower (R := K) (separableClosure F (AlgebraicClosure F))

theorem fixed_by_inertia (i : FinEmbedding Ω v)
    (L : IntermediateField K Ω) [NumberField L] [IsGalois K L]
    (hL : ∀ w : FinPlace L, w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    finInertia v ≤ L.fixingSubgroup.comap (atFin i) := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  let : IsSepClosure F C := IsSepClosure.of_isAlgClosure_of_perfectField F C
  let β := IsSepClosure.equiv F C C₀
  let j : Ω →ₐ[K] C₀ := (β.restrictScalars K).toAlgHom.comp i
  let w := numberFieldEmbeddingPrime v (j.comp L.val)
  have hw : w.asIdeal.LiesOver v.asIdeal := numberField_embeddingPrime_liesOver v (j.comp L.val)
  intro g hg
  have he := (numberField_frobenius_and_inertia_of_embeddingPrime v (j.comp L.val)
    (hL w hw)).2 (β.autCongr g) ((unramifiedDegree_autCongr β g).trans hg)
  have same : decompHom F j (β.autCongr g) = decompHom F i g := by
    simpa only [AlgEquiv.autCongr_refl,MulEquiv.refl_apply] using
      decompHom_autCongr_of_commutes (AlgEquiv.refl : Ω ≃ₐ[K] Ω) β i j (fun _ => rfl) g
  rw [decompHom_comp_val, MonoidHom.comp_apply, same] at he
  rw [Subgroup.mem_comap, ← L.restrictNormalHom_ker, MonoidHom.mem_ker]
  exact he

end Native

theorem ramification_finite (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    {A : Gal(Ω/K) →* H} (ha : IsLocallyConstant A) : (ramification j A).Finite := by
  let L := IntermediateField.fixedField A.ker
  have hf : L.fixingSubgroup = A.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨A.ker,ha.isClosed_fiber 1⟩
  let : FiniteDimensional K L := by
    apply (InfiniteGalois.isOpen_iff_finite L).mp
    rw [hf]
    exact ha.isOpen_fiber 1
  let : IsGalois K L := by
    apply (InfiniteGalois.normal_iff_isGalois L).mp
    rw [hf]
    infer_instance
  let : NumberField L := NumberField.of_module_finite K L
  refine ((finite_setOf_ramified K L).image (HeightOneSpectrum.under (𝓞 K))).subset ?_
  intro v hv
  by_contra he
  apply hv
  have hL : ∀ w : FinPlace L, w.asIdeal.LiesOver v.asIdeal → w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    fun w hw => Classical.byContradiction fun hh => he ⟨w,hh,HeightOneSpectrum.ext hw.over.symm⟩
  have h := fixed_by_inertia v (j v) L hL
  rw [hf] at h
  exact h

#print axioms ramification_finite

end NewProof.Local
