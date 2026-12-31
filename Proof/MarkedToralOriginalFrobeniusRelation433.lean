module

public import MarkedToralSimultaneousOriginalMarks433

@[expose] public section


/-! Arithmetic Frobenius acts on the original tame inertia quotient by
the residue cardinality. The relation holds for the same original
representatives as the normalized Kummer marking. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.LocalField ValuativeRel MarkedToralNativeInertia
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1500000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "I" => inertiaGroup F Ω
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W
local notation "Q" => Nat.card 𝓀[F]

theorem markedToral_originalFrobeniusRelation433 (φ : G) (hφ : unramifiedDegree F Ω φ=Multiplicative.ofAdd 1)
    (τ : I) : q φ*q τ.val*(q φ)⁻¹=(q τ.val)^Q := by
  let t : I := ⟨φ*τ.val*φ⁻¹,(show (I).Normal from inferInstance).conj_mem _ τ.property _⟩
  have hrel (v : 𝒪[F]) (hv : Irreducible v) (i : Level F) : reading v hv i t=(reading v hv i τ)^Q := by
    let m := (i.val : ℕ)
    let γ : Ωˣ := chosenRoot v hv i
    let δ := Units.map φ.symm.toMonoidHom γ
    let act := Units.map φ.toMonoidHom
    have hγ : (γ : Ω)^m=algebraMap F Ω (v : F) := chosenRoot_pow v hv i
    have hδ : δ^m=γ^m := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
      change (φ.symm (γ : Ω)) ^ m = _
      rw [←map_pow, hγ, φ.symm.commutes]
    have cancel : act δ=γ := Units.ext (φ.apply_symm_apply (γ : Ω))
    have hconj : ratioUnit γ t.val = act (ratioUnit δ τ.val) := by
      unfold ratioUnit
      rw [map_mul,map_inv,cancel]
      rfl
    have rr : ratioUnit δ τ.val = ratioUnit γ τ.val := ratio_independent m i.property δ γ hδ τ
    have hroot : (ratioUnit γ τ.val : Ω)∈unramifiedRoots F Ω := (mem_unramifiedRoots_iff (K := F)).2
      ⟨m,i.property,by rw [←Units.val_pow_eq_pow_val,ratioUnit_pow v m γ hγ τ.val,Units.val_one]⟩
    apply Subtype.ext
    change ratioUnit γ t.val=(ratioUnit γ τ.val)^Q
    rw [hconj,rr]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact (unramifiedDegree_eq_ofAdd_one_iff φ).mp hφ _ hroot
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have wild : (t/τ^Q).val∈W := by
    apply wild_of_all_readings v hv
    intro i
    rw [map_div,map_pow,hrel,div_self']
  have eq : q t.val=q ((τ^Q).val) := QuotientGroup.eq_iff_div_mem.mpr wild
  change q (φ*τ.val*φ⁻¹)=q (τ.val^Q) at eq
  simpa only [map_mul,map_pow,map_inv] using eq

#print axioms markedToral_originalFrobeniusRelation433
end LiftingAudit
