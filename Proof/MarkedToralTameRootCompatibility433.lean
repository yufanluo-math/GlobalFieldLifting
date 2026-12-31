module

public import MarkedToralAbsoluteTameCoordinate433

@[expose] public section


/-! Kummer readings on inertia are independent of the chosen root of a
fixed uniformizer. The higher level's kernel contains all the information
needed to compare readings at every divisor of its degree. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
open IsLocalRing ValuativeRel GroundTheory.LocalField
set_option Elab.async false
set_option maxHeartbeats 1000000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
local notation "I" => inertiaGroup F Ω
variable (v : 𝒪[F]) (m : ℕ) (hm : (m : 𝓀[F])≠0)
  (γ : Ωˣ) (hγ : (γ : Ω)^m=algebraMap F Ω (v : F))

include hm in
theorem ratio_independent (δ : Ωˣ) (eq : γ^m=δ^m) (g : I) :
    ratioUnit γ g.val=ratioUnit δ g.val := by
  let f := Units.map g.val.toMonoidHom
  have hu : (γ*δ⁻¹)^m=1 := by rw [mul_pow,inv_pow,eq,mul_inv_cancel]
  have fix : f (γ*δ⁻¹)=γ*δ⁻¹ :=
    Units.ext (fixes_rootOfUnity g m hm ((γ*δ⁻¹ : Ωˣ) : Ω) (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hu))
  change f γ*γ⁻¹=f δ*δ⁻¹
  rw [map_mul,map_inv] at fix
  calc
    _ = (f γ*(f δ)⁻¹)*(f δ*γ⁻¹) := by group
    _ = _ := by rw [fix]; simp [mul_comm,mul_left_comm,mul_assoc]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F Ω] in
theorem ratio_pow_root (δ : Ωˣ) (d : ℕ) (g : I) :
    ratioUnit (δ^d) g.val=(ratioUnit δ g.val)^d := by
  simp only [ratioUnit,map_pow,mul_pow,inv_pow]

theorem coordinate_eq_one_iff (g : I) :
    coordinate v m hm γ hγ g=1 ↔ g.val (γ : Ω)=γ := by
  constructor
  · intro h
    have he := congrArg (fun a : rootsOfUnity m Ω => (a.val : Ω)) h
    change (ratioUnit γ g.val : Ω)=1 at he
    rw [ratioUnit_val] at he
    exact (mul_inv_eq_one₀ γ.ne_zero).mp he
  · intro h
    apply Subtype.ext
    apply Units.ext
    change (ratioUnit γ g.val : Ω)=1
    rw [ratioUnit_val,h,mul_inv_cancel₀ γ.ne_zero]

theorem coordinate_ker_le_of_dvd (n : ℕ) (hn : (n : 𝓀[F])≠0) (hd : m ∣ n)
    (δ : Ωˣ) (hδ : (δ : Ω)^n=algebraMap F Ω (v : F)) :
    (coordinate v n hn δ hδ).ker ≤ (coordinate v m hm γ hγ).ker := by
  intro g hg
  obtain ⟨d,hd⟩ := hd
  have he : γ^m = (δ^d)^m := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,←pow_mul,mul_comm d m,←hd,hδ,hγ]
  have rδ : ratioUnit δ g.val=1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  change ratioUnit γ g.val=1
  rw [ratio_independent m hm γ (δ^d) he,ratio_pow_root,rδ,one_pow]

#print axioms ratio_independent
#print axioms coordinate_eq_one_iff
#print axioms coordinate_ker_le_of_dvd
end LiftingAudit.MarkedToralNativeInertia
