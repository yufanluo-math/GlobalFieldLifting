module

public import MarkedToralAbsoluteInertiaOrbit433
public import GroundTheory.ProfiniteCohomology.GaloisModules.Discrete
public import GroundTheory.ProfiniteCohomology.DiscreteModules.IsDiscreteRepIffForallExistsOpenNormalSubgroup
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section


/-! The normalized Kummer ratio at a finite tame level, evaluated on the
original inertia group, is a surjective locally constant homomorphism. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
open IsLocalRing ValuativeRel GroundTheory.LocalField GroundTheory.ProfCoh
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
local notation "G" => Gal(Ω/F)
local notation "I" => inertiaGroup F Ω
variable (v : 𝒪[F]) (hv : Irreducible v) (m : ℕ) (hm : (m : 𝓀[F])≠0)
  (γ : Ωˣ) (hγ : (γ : Ω)^m=algebraMap F Ω (v : F))

omit [IsSepClosure F Ω] in
include hm in
theorem closure_cast_nonzero : (m : Ω)≠0 := by
  intro h
  have hf : (m : F)=0 := (algebraMap F Ω).injective (by simpa only [map_natCast,map_zero] using h)
  have ho : (m : 𝒪[F])=0 := Subtype.ext hf
  exact hm (by simpa only [map_natCast,map_zero] using congrArg (IsLocalRing.residue 𝒪[F]) ho)

include hv hm in
theorem exists_uniformizer_root : ∃ x : Ωˣ, (x : Ω)^m=algebraMap F Ω (v : F) := by
  let : NeZero (m : Ω) := ⟨closure_cast_nonzero m hm⟩
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  obtain ⟨x,hx⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap F Ω (v : F)) m
  have hp : (v : F)≠0 := fun h => hv.ne_zero (Subtype.ext h)
  have hm' : m≠0 := fun h => hm (h ▸ Nat.cast_zero)
  have hxn : x≠0 := by intro h; rw [h,zero_pow hm'] at hx; exact (_root_.map_ne_zero (algebraMap F Ω)).2 hp hx.symm
  exact ⟨Units.mk0 x hxn,hx⟩

def ratioUnit (g : G) : Ωˣ := Units.map g.toMonoidHom γ * γ⁻¹

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F Ω] in
theorem ratioUnit_val (g : G) : (ratioUnit γ g : Ω) = g (γ : Ω)*(γ : Ω)⁻¹ := by simp [ratioUnit]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F Ω] in
include hγ in
theorem ratioUnit_pow (g : G) : ratioUnit γ g ^ m=1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,ratioUnit_val,Units.val_one]
  rw [mul_pow,←map_pow g,hγ,AlgEquiv.commutes,inv_pow,hγ]
  exact mul_inv_cancel₀ (by rw [←hγ]; exact pow_ne_zero _ γ.ne_zero)

def coordinate : I →* rootsOfUnity m Ω where
  toFun g := ⟨ratioUnit γ g.val,ratioUnit_pow v m γ hγ g.val⟩
  map_one' := Subtype.ext (mul_inv_cancel γ)
  map_mul' g h := by
    apply Subtype.ext
    let act := Units.map g.val.toMonoidHom
    have hh : act (ratioUnit γ h.val)=ratioUnit γ h.val := by
      apply Units.ext
      exact fixes_rootOfUnity g m hm _ (congrArg Units.val (ratioUnit_pow v m γ hγ h.val))
    change act (Units.map h.val.toMonoidHom γ)*γ⁻¹ = (act γ*γ⁻¹) * (ratioUnit γ h.val)
    rw [←hh]
    change act (Units.map h.val.toMonoidHom γ)*γ⁻¹ = (act γ*γ⁻¹)*act (Units.map h.val.toMonoidHom γ*γ⁻¹)
    rw [map_mul,map_inv]
    simp only [mul_comm,mul_left_comm,mul_assoc,mul_inv_cancel,mul_one]

theorem coordinate_locallyConstant : IsLocallyConstant (coordinate v m hm γ hγ) := by
  have f : IsLocallyConstant (fun g : G => g (γ : Ω)) := isLocallyConstant_apply (galAdd F Ω) (γ : Ω)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(f.comp_continuous (continuous_subtype_val (p := fun g : G => g∈I))).eventually_eq g] with h he
  apply Subtype.ext
  apply Units.ext
  change (ratioUnit γ h.val : Ω)=(ratioUnit γ g.val : Ω)
  rw [ratioUnit_val,ratioUnit_val]
  exact congrArg (fun z : Ω => z*(γ : Ω)⁻¹) he

variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
include hv in
theorem coordinate_surjective : Function.Surjective (coordinate v m hm γ hγ) := by
  intro ξ
  have hm' : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ Nat.cast_zero)
  have hx : (((ξ.val : Ω)*γ) : Ω)^m=algebraMap F Ω (v : F) := by
    rw [mul_pow,show ((ξ.val : Ω)^m)=1 from congrArg Units.val ξ.property,one_mul,hγ]
  obtain ⟨g,hg⟩ := inertia_transitive_uniformizer_binomial hv hm' (γ : Ω) ((ξ.val : Ω)*γ) hγ hx
  refine ⟨g,Subtype.ext (Units.ext ?_)⟩
  change (ratioUnit γ g.val : Ω)=(ξ.val : Ω)
  rw [ratioUnit_val,hg,mul_assoc,mul_inv_cancel₀ γ.ne_zero,mul_one]

#print axioms exists_uniformizer_root
#print axioms coordinate_locallyConstant
#print axioms coordinate_surjective
end LiftingAudit.MarkedToralNativeInertia
