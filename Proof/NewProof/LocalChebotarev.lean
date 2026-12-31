module

public import NewProof.Chebotarev
public import NewProof.LocalSupport
public import NewProof.LocalFrames
public import NumberFieldFramedFrobenius
public import NumberFieldSelectedSeparableRestriction
public import NumberFieldSpectralFrobeniusNativeDegree

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Chebotarev on the concrete sites of a number field. The upper
prime determines the embedding. At that embedding, every lift of
arithmetic Frobenius has the prescribed image since inertia acts
trivially on the finite cutout field. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.Global
open GroundTheory.LocalField LiftingAudit
set_option maxSynthPendingDepth 3
set_option quotPrecheck false

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

section Native
variable (v : FinPlace K)

local notation "F" => v.adicCompletion K
local notation "C" => AlgebraicClosure F
local notation "C₀" => SeparableClosure F
local instance : Algebra K C₀ :=
  IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F C₀ :=
  IntermediateField.isScalarTower (R := K) (separableClosure F (AlgebraicClosure F))

theorem embedding_at_prime (L : IntermediateField K Ω) [FiniteDimensional K L]
    [NumberField L] [IsGalois K L] (g : Gal(Ω/K))
    (w : FinPlace L) (hw : w.asIdeal.LiesOver v.asIdeal)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (hf : arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = AlgEquiv.restrictNormalHom L g) :
    ∃ (i : FinEmbedding Ω v) (φ : FinGroup v), finDegree v φ = Multiplicative.ofAdd 1 ∧
      AlgEquiv.restrictNormalHom L (atFin i φ) = AlgEquiv.restrictNormalHom L g := by
  let : CharZero F := Algebra.charZero_of_charZero K F
  let : IsSepClosure F C := IsSepClosure.of_isAlgClosure_of_perfectField F C
  let e := IsSepClosure.equiv K Ω (SeparableClosure K)
  let β := IsSepClosure.equiv F C₀ C
  let P : Ideal.primesOver v.asIdeal (𝓞 L) := ⟨w.asIdeal,w.isPrime,hw⟩
  have h := Native.numberField_atPrime_arithFrobAt v w hw he
  rw [hf] at h
  obtain ⟨j,σ,hσ,hs⟩ := numberFieldSelectedSeparableRestriction e v L P
    (AlgEquiv.restrictNormalHom L g) h
  let i : FinEmbedding Ω v := (β.restrictScalars K).toAlgHom.comp j
  have same : decompHom F i (β.autCongr σ) = decompHom F j σ := by
    simpa only [AlgEquiv.autCongr_refl,MulEquiv.refl_apply] using
      decompHom_autCongr_of_commutes (AlgEquiv.refl : Ω ≃ₐ[K] Ω) β j i (fun _ => rfl) σ
  refine ⟨i,β.autCongr σ,(unramifiedDegree_autCongr β σ).trans
    (numberFieldSpectralFrobenius_nativeDegree v σ hσ),?_⟩
  rw [atFin,same,hs]

end Native

theorem Orientation.chebotarev (M : Orientation K) : Chebotarev (M.sites Ω) := by
  classical
  intro H _ _ A ha g avoid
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
  have fin : Set.Finite {v : FinPlace K | Sum.inl v ∈ avoid} :=
    avoid.finite_toSet.preimage Sum.inl_injective.injOn
  obtain ⟨v,hv,hu,w,hw,he⟩ := LiftingAudit.NumberField.exists_exact_framed_frobenius
    (AlgEquiv.restrictNormalHom L g) fin
  obtain ⟨i,φ,hφ,hr⟩ := embedding_at_prime v L g w hw (hu w hw) he
  have hk := fixed_by_inertia v i L hu
  rw [hf] at hk
  refine ⟨.finite v i 0,hv,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hk hx
  · have hA : A (atFin i φ) = A g := by
      apply div_eq_one.mp
      rw [←map_div,←MonoidHom.mem_ker,←hf,←L.restrictNormalHom_ker,MonoidHom.mem_ker]
      rw [map_div,hr,div_self']
    have hd : M.frob v i 0 / φ ∈ finInertia v := by
      rw [finInertia,MonoidHom.mem_ker,map_div,M.frob_degree,hφ,div_self']
    have h0 : A (atFin i (M.frob v i 0 / φ)) = 1 := hk hd
    rw [map_div,map_div,hA,div_eq_one] at h0
    exact h0

#print axioms Orientation.chebotarev
end NewProof.Local
