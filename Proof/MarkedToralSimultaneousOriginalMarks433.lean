module

public import MarkedToralAbsoluteTameSystem433
public import MarkedToralNormalizedCompactGenerator433
public import MarkedToralOriginalTameMarks433
public import SeedKummerPrescribedTameMark

@[expose] public section


/-! On the original absolute local Galois group, choose arithmetic
Frobenius and one tame inertia generator which induces the prescribed
primitive root on the prescribed p-th root of the given uniformizer. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel MarkedToralNativeInertia
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option hygiene false
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "I" => inertiaGroup F Ω
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W
variable (p : ℕ+) (e : Additive (rootsOfUnity (p : ℕ) Ω) ≃+ ZMod p)
  (hu : IsUnit ((p : ℕ) : 𝒪[F])) (v : 𝒪[F]) (hv : Irreducible v)
  (γ : Ωˣ) (hγ : (γ : Ω)^(p : ℕ)=algebraMap F Ω (v : F))

include hu hv hγ in
theorem markedToral_existsOriginalTameGenerator433 :
    ∃ τ : G, τ∈I ∧ MarkedToralOriginalTameGenerator433 τ ∧
      τ (γ : Ω)=((seedMarkedRoot p e : Ωˣ) : Ω)*(γ : Ω) := by
  have hpn : ((p : ℕ) : 𝓀[F])≠0 := by simpa only [map_natCast] using (hu.map (IsLocalRing.residue 𝒪[F])).ne_zero
  let j₀ : Level F := ⟨p,hpn⟩
  let D (i : Level F) : Type := ↥(rootsOfUnity (i.val : ℕ) Ω)
  let r (i : Level F) : I →* D i := reading v hv i
  let z : D j₀ := (e.symm 1).toMul
  have gen (y : D j₀) : ∃ n : ℕ, z^n=y := by
    let b := e (Additive.ofMul y)
    refine ⟨b.val,congrArg Additive.toMul (e.injective ?_)⟩
    change e (b.val • e.symm 1)=e (Additive.ofMul y)
    rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  let : CompactSpace I := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed (maximalUnramifiedExtension F Ω)).isCompact
  obtain ⟨τ,read,all⟩ := normalizedCompactGenerator D r (reading_locallyConstant v hv) (reading_surjective v hv)
    (reading_directed v hv) j₀ z gen
  refine ⟨τ.val,τ.property,?_,?_⟩
  · intro y hy
    let y' : I := ⟨y,hy⟩
    obtain ⟨x,hx,he⟩ := all y'
    have wild : (x/y').val∈W := by
      apply wild_of_all_readings v hv
      intro j
      rw [map_div,show reading v hv j x=reading v hv j y' from he j,div_self']
    have eq : q x.val=q y := QuotientGroup.eq_iff_div_mem.mpr wild
    rw [←eq]
    let f : I → Gal(Ω/F) ⧸ W := fun a => q a.val
    have cf : Continuous f := QuotientGroup.continuous_mk.comp continuous_subtype_val
    have hs : Set.range (fun n : ℤ => τ^n) ⊆ f ⁻¹' closure (Set.range (fun n : ℤ => (q τ.val)^n)) := by
      rintro _ ⟨n,rfl⟩
      apply subset_closure
      exact ⟨n,(map_zpow q τ.val n).symm⟩
    exact closure_minimal hs (isClosed_closure.preimage cf) hx
  · have eq : γ^(p : ℕ)=(chosenRoot v hv j₀ : Ωˣ)^(p : ℕ) := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,hγ]
      exact (chosenRoot_pow v hv j₀).symm
    have hr : ratioUnit γ τ.val=seedMarkedRoot p e :=
      (ratio_independent (p : ℕ) hpn γ (chosenRoot v hv j₀) eq τ).trans (congrArg Subtype.val read)
    have hr' := congrArg Units.val hr
    rw [ratioUnit_val] at hr'
    calc
      _ = (τ.val (γ : Ω)*(γ : Ω)⁻¹)*(γ : Ω) := by rw [mul_assoc,inv_mul_cancel₀ γ.ne_zero,mul_one]
      _ = _ := by rw [hr']

include hu hv hγ in
theorem markedToral_existsSimultaneousOriginalMarks433 :
    ∃ φ τ : G, unramifiedDegree F Ω φ=Multiplicative.ofAdd 1 ∧ τ∈I ∧
      MarkedToralOriginalTameGenerator433 τ ∧ τ (γ : Ω)=((seedMarkedRoot p e : Ωˣ) : Ω)*(γ : Ω) := by
  obtain ⟨φ,hφ⟩ := unramifiedDegree_surjective (K := F) (Ω := Ω) (Multiplicative.ofAdd 1)
  obtain ⟨τ,hi,ht,hroot⟩ := markedToral_existsOriginalTameGenerator433 p e hu v hv γ hγ
  exact ⟨φ,τ,hφ,hi,ht,hroot⟩

#print axioms markedToral_existsOriginalTameGenerator433
#print axioms markedToral_existsSimultaneousOriginalMarks433
end LiftingAudit
