module

public import NewProof.LocalInertiaUniform
public import NewProof.LocalScalarRoot
public import NewProof.GradedDet
public import NewProof.AuxTameStep

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integrating a traceless centralizer vector without assuming that n is
a unit. The determinant error has twice the displacement depth. Dividing
by a principal n-th root leaves the required first-order terms unchanged. -/
noncomputable section
namespace NewProof.Local.Inertia
open Matrix LiftingAudit AuxTame IsLocalRing

variable {R ι β : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {π q : R} {k e m : ℕ} {A : β → GL ι R}
local notation "M" => Matrix ι ι R

theorem central_det (U : M) (ht : U.trace = 0) :
    π^(k+k) ∣ (1 + π^k • U).det - 1 := by
  apply scalar_eq.mp
  let f := principalAdicMk π (k+k)
  change f (1 + π^k • U).det = f 1
  rw [RingHom.map_det,map_add,map_one,map_smul_matrix]
  have hh : f (π^k) * f (π^k) = 0 := by
    rw [← map_mul, ← pow_add]
    exact scalar_zero.mpr (dvd_refl _)
  have hd : ∀ i j a b, (f (π^k) • f.mapMatrix U) i j * (f (π^k) • f.mapMatrix U) a b = 0 := by
    intro i j a b
    rw [Matrix.smul_apply, Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,hh,zero_mul]
  rw [Graded.det_square_zero hd, Matrix.trace_smul, ← AuxTame.map_trace,
    ht,map_zero,smul_zero,add_zero,map_one]

variable [IsLocalRing R] [IsAdicComplete (principalAdicIdeal π) R]

theorem central_move (hp : π ∈ maximalIdeal R) (hq : (Fintype.card ι:R)*q = π^e)
    (hm : e < m) (hm' : m+e ≤ k+k) (hk : k ≤ m)
    {U : M} (hu : U ∈ traceless A) :
    ∃ Y : GL ι R, GeneralLinearGroup.det Y = 1 ∧ (∀ i, Commute Y (A i)) ∧
      red π k Y = 1 ∧ readM π m Y.val = readM π m (1 + π^k • U) := by
  obtain ⟨hc,ht⟩ := mem_traceless.mp hu
  let D := 1 + π^k • U
  have hd : π^(m+e) ∣ D.det - 1 := (pow_dvd_pow π hm').trans (central_det U ht)
  obtain ⟨x,hx,hpow⟩ := scalar_root hq hm hd
  have hu' : IsUnit x := by
    apply isUnit_of_map_unit (residue R)
    have hmem : x-1 ∈ maximalIdeal R := (maximalIdeal R).mem_of_dvd
      (dvd_trans (dvd_pow_self π (show m ≠ 0 by omega)) hx) hp
    have hr := (residue_eq_zero_iff _).mpr hmem
    rw [map_sub,map_one,sub_eq_zero] at hr
    rw [hr]
    exact isUnit_one
  let v := hu'.unit⁻¹.val
  have hv : v * x = 1 := hu'.unit.inv_val
  have he : (v • D).det = 1 := by
    rw [det_smul,← hpow,← mul_pow,hv,one_pow]
  have hunit : IsUnit (v • D) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [he]; exact isUnit_one)
  have hred (r : ℕ) (hr : r ≤ m) : readM π r hunit.unit.val = readM π r D := by
    have hx' : principalAdicMk π r x = principalAdicMk π r 1 :=
      scalar_eq.mpr ((pow_dvd_pow π hr).trans hx)
    have he' := congrArg (principalAdicMk π r) hv
    rw [map_mul,hx',map_one,mul_one] at he'
    rw [hunit.unit_spec,readM,map_smul_matrix,he',one_smul]
  refine ⟨hunit.unit,Units.ext he,?_,?_,hred m le_rfl⟩
  · intro i
    apply Units.ext
    change (v • D) * (A i).val = (A i).val * (v • D)
    have hc' := (act_iff_commute _ _).mp (mem_central.mp hc i)
    rw [Matrix.smul_mul,Matrix.mul_smul,show D = _ from rfl,add_mul,mul_add,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul,hc'.eq]
  · apply Units.ext
    change readM π k hunit.unit.val = 1
    rw [hred k hk,show D = _ from rfl,readM,map_add,map_one,map_smul_matrix,
      scalar_zero.mpr (dvd_refl _),zero_smul,add_zero]

#print axioms central_move
end NewProof.Local.Inertia
