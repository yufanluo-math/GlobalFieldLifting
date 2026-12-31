module

public import MarkedToralOriginalFrobeniusRelation433

@[expose] public section


/-! Simultaneous local markings for the literal primitive root of unity
specified by the manuscript, with the actual tame Frobenius relation. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.LocalField ValuativeRel MarkedToralNativeInertia
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option quotPrecheck false
set_option hygiene false

theorem markedToral_coordinatesForPrescribedRoot433 {Ω : Type} [Field Ω]
    (p : ℕ+) (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ (p : ℕ)) :
    ∃ e : Additive (rootsOfUnity (p : ℕ) Ω) ≃+ ZMod p, seedMarkedRoot p e=ζ := by
  let c : Subgroup.zpowers ζ ≃* rootsOfUnity (p : ℕ) Ω := MulEquiv.subgroupCongr hζ.zpowers_eq
  let e := (hζ.zmodEquivZPowers.trans c.toAdditive).symm
  refine ⟨e,?_⟩
  change ((c (hζ.zmodEquivZPowers 1).toMul : rootsOfUnity (p : ℕ) Ω) : Ωˣ)=ζ
  have hone := hζ.zmodEquivZPowers_apply_coe_nat 1
  simp only [Nat.cast_one,pow_one] at hone
  rw [hone]
  rfl

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "G" => Gal(Ω/F)
local notation "I" => inertiaGroup F Ω
local notation "q" => QuotientGroup.mk' (wildInertiaGroup F Ω)
variable (p : ℕ+) (ζ : Ωˣ) (hζ : IsPrimitiveRoot ζ (p : ℕ))
  (hu : IsUnit ((p : ℕ) : 𝒪[F])) (v : 𝒪[F]) (hv : Irreducible v)

include hζ hu hv in
theorem markedToral_originalMarksForPrescribedRoot433 (γ : Ωˣ) (hγ : (γ : Ω)^(p : ℕ)=algebraMap F Ω (v : F)) :
    ∃ φ τ : G, unramifiedDegree F Ω φ=Multiplicative.ofAdd 1 ∧ τ∈I ∧ MarkedToralOriginalTameGenerator433 τ ∧
      τ (γ : Ω)=(ζ : Ω)*(γ : Ω) ∧ q φ*q τ*(q φ)⁻¹=(q τ)^Nat.card 𝓀[F] := by
  obtain ⟨e,he⟩ := markedToral_coordinatesForPrescribedRoot433 p ζ hζ
  obtain ⟨φ,τ,hφ,hi,ht,hR⟩ := markedToral_existsSimultaneousOriginalMarks433 p e hu v hv γ hγ
  refine ⟨φ,τ,hφ,hi,ht,?_,markedToral_originalFrobeniusRelation433 φ hφ ⟨τ,hi⟩⟩
  exact he ▸ hR

include hζ hu hv in
theorem markedToral_existsOriginalRootAndMarks433 :
    ∃ (γ : Ωˣ) (φ τ : G), (γ : Ω)^(p : ℕ)=algebraMap F Ω (v : F) ∧
      unramifiedDegree F Ω φ=Multiplicative.ofAdd 1 ∧ τ∈I ∧ MarkedToralOriginalTameGenerator433 τ ∧
      τ (γ : Ω)=(ζ : Ω)*(γ : Ω) ∧ q φ*q τ*(q φ)⁻¹=(q τ)^Nat.card 𝓀[F] := by
  have hp : ((p : ℕ) : 𝓀[F])≠0 := by simpa only [map_natCast] using (hu.map (IsLocalRing.residue 𝒪[F])).ne_zero
  obtain ⟨γ,hγ⟩ := exists_uniformizer_root (Ω := Ω) v hv (p : ℕ) hp
  obtain ⟨φ,τ,hφ,hi,ht,hR,hrel⟩ := markedToral_originalMarksForPrescribedRoot433 p ζ hζ hu v hv γ hγ
  exact ⟨γ,φ,τ,hγ,hφ,hi,ht,hR,hrel⟩

#print axioms markedToral_coordinatesForPrescribedRoot433
#print axioms markedToral_originalMarksForPrescribedRoot433
#print axioms markedToral_existsOriginalRootAndMarks433
end LiftingAudit
