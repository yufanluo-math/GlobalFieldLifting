module

public import NewProof.MainConjugacy
public import AbsoluteInertiaConjugation433
public import ActualCanonicalInertiaImage
public import ActualGroundTheoryInertiaComparison

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Identify the kernel of local unramified degree with intrinsic
valuation inertia, then pass from one prolongation to every prolongation. -/
noncomputable section
namespace NewProof.Number
open IsDedekindDomain GroundTheory.ProfCoh GroundTheory.LocalField NumberField
  LiftingAudit NewProof.Local IsLocalRing
open FunctionFieldRestrictedLocalization ValuationInertiaPullback
  SpectralAdicProlongation ActualCanonicalInertiaImage ActualGroundTheoryInertiaComparison
  ActualAdicUnramifiedQuotient
open scoped Pointwise Classical
set_option maxRecDepth 6800
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 130000
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] {H : Type} [Group H]
local notation "Σ₀" => SeparableClosure K
local notation "Ω₀" => AlgebraicClosure K
variable (v : FinPlace K)
local notation "F" => v.adicCompletion K
local notation "C" => AlgebraicClosure F
local notation "C₀" => SeparableClosure F
local instance : Algebra K C₀ :=
  IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F C₀ :=
  IntermediateField.isScalarTower (R := K) (separableClosure F (AlgebraicClosure F))
local notation "ι" => closureEmbedding K (𝓞 K) v
local notation "w₀" => (closureValuation K v).valuationSubring.comap (ι).toRingHom

theorem over_prime : (w₀).comap (algebraMap K Σ₀) = (v.valuation K).valuationSubring := by
  ext x
  change ι (algebraMap K Σ₀ x) ∈ (closureValuation K v).valuationSubring ↔ _
  rw [(ι).commutes,IsScalarTower.algebraMap_apply K F C₀]
  change algebraMap K F x ∈ (closureValuation K v).valuationSubring.comap (algebraMap F C₀) ↔ _
  rw [comap_closureValuation]
  change Valued.v (algebraMap K F x) ≤ 1 ↔ v.valuation K x ≤ 1
  rw [show Valued.v (algebraMap K F x) = v.valuation K x from
    v.valuedAdicCompletion_eq_valuation' x]

theorem canonical_inertia (j : FinEmbedding Ω₀ v) (ρ : Gal(Ω₀/K) →* H)
    (h : finInertia v ≤ (ρ.comp (atFin j)).ker)
    (e : Σ₀ ≃ₐ[K] Ω₀) :
    inertia K w₀ ≤ (ρ.comp e.autCongr.toMonoidHom).ker := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  let : IsSepClosure F C := IsSepClosure.of_isAlgClosure_of_perfectField F C
  let : Fintype (ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  let f := IsSepClosure.equiv F C₀ C
  let i := (f.restrictScalars K).toAlgHom.comp ((ι).comp e.symm.toAlgHom)
  have hi : ∀ x : Σ₀, i (e x) = f (ι x) := by
    intro x
    change f (ι (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  rw [← actual_native_inertia_image_eq K v]
  rintro _ ⟨g,hg,rfl⟩
  have hg' : unramifiedDegree F C₀ g = 1 := by
    apply MonoidHom.mem_ker.mp
    rw [ker_unramifiedDegree]
    exact residue_kernel_le_inertiaGroup K v hg
  have hg'' : f.autCongr g ∈ finInertia v := (unramifiedDegree_autCongr f g).trans hg'
  have he := unramified_independent v j i ρ h hg''
  change ρ (e.autCongr (decompHom F ι g)) = 1
  rw [← decompHom_autCongr_of_commutes e f ι i hi g]
  exact he

theorem all_inertia (j : FinEmbedding Ω₀ v) (ρ : Gal(Ω₀/K) →* H)
    (h : finInertia v ≤ (ρ.comp (atFin j)).ker)
    (w : ValuationSubring Ω₀) (hw : w.comap (algebraMap K Ω₀) = (v.valuation K).valuationSubring)
    (g : w.decompositionSubgroup K) (hg : g ∈ w.inertiaSubgroup K) : ρ g.val = 1 := by
  let : IsSepClosure K Ω₀ := IsSepClosure.of_isAlgClosure_of_perfectField K Ω₀
  let e := IsSepClosure.equiv K Σ₀ Ω₀
  let r := e.toAlgHom.toRingHom
  have comp : r.comp (algebraMap K Σ₀) = algebraMap K Ω₀ := RingHom.ext e.commutes
  have restr : (w.comap r).comap (algebraMap K Σ₀) = (v.valuation K).valuationSubring := by
    rw [ValuationSubring.comap_comap, comp, hw]
  have eq (x : Σ₀) : r (e.autCongr.symm g.val x) = g.val (r x) :=
    e.apply_symm_apply (g.val (e x))
  obtain ⟨t,ht,hi⟩ := inertia_restrict w r (e.autCongr.symm g.val) g eq hg
  obtain ⟨σ,hσ⟩ := conjugacy v (w.comap r) w₀ restr (over_prime v)
  have hm := conj_mem_inertia K σ (w.comap r) t.val ⟨t,hi,rfl⟩
  rw [hσ,ht] at hm
  have h₁ := canonical_inertia v j ρ h e hm
  change ρ (e.autCongr (σ * e.autCongr.symm g.val * σ⁻¹)) = 1 at h₁
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply] at h₁
  exact (mul_left_cancel ((mul_right_cancel (h₁.trans
    (mul_inv_cancel (ρ (e.autCongr σ))).symm)).trans (mul_one _).symm))

#print axioms all_inertia
end NewProof.Number
end
