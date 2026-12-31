module

public import NewProof.AuxTameUnits

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# First-order relative motion and the exact cost of conjugation
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix LiftingAudit IsLocalRing
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {π : R} {a r l : ℕ}
local notation "M" => Matrix I I R

theorem perturb_unit [IsLocalRing R] (hπ : π ∈ maximalIdeal R) (hl : 0 < l) (U : M) :
    ∃ P : GL I R, P.val = 1 + π^l • U ∧ red π l P = 1 := by
  have hu : IsUnit (1 + π^l • U) := by
    apply (Matrix.isUnit_iff_isUnit_det _).2
    apply isUnit_of_map_unit (residue R)
    have hz : residue R π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
    rw [RingHom.map_det,map_add,map_one,map_smul_matrix,map_pow,hz,zero_pow hl.ne',
      zero_smul,add_zero,det_one]
    exact isUnit_one
  refine ⟨hu.unit,rfl,Units.ext ?_⟩
  change (principalAdicMk π l).mapMatrix (1 + π^l • U) = 1
  rw [map_add,map_one,map_smul_matrix,scalar_zero.mpr (dvd_refl _),zero_smul,add_zero]

theorem first_order_mul {t : R} (ht : t*t = 0) (U V : M) :
    (1 + t • U) * (1 + t • V) = 1 + t • (U + V) := by
  rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ht,zero_smul,smul_add]
  abel

theorem conjugate_relative {t : R} (ht : t*t = 0) {P : GL I R} {U : M}
    (hp : P.val = 1 + t • U) {V W : GL I R} {B : M}
    (hw : W.val * V⁻¹.val = 1 + t • B) :
    (P * W * P⁻¹).val * V⁻¹.val = 1 + t • (cob V U + B) := by
  have hwi : W.val = (1 + t • B) * V.val := by
    rw [← hw,mul_assoc,Units.inv_mul, mul_one]
  have haux : (1 + t • (V.val * U * V⁻¹.val)) * V.val = V.val * P.val := by
    rw [hp,add_mul,one_mul,Matrix.smul_mul,mul_assoc _ V⁻¹.val,Units.inv_mul,mul_one,
      mul_add,mul_one,Matrix.mul_smul]
  have hh : P.val * W.val = (1 + t • (cob V U + B)) * (V.val * P.val) := by
    rw [← haux,← mul_assoc,first_order_mul ht,hwi,hp,← mul_assoc,first_order_mul ht]
    congr 3
    change U + B = U - V.val * U * V⁻¹.val + B + V.val * U * V⁻¹.val
    abel
  rw [Units.val_mul,Units.val_mul,hh,mul_assoc _ _ P⁻¹.val,mul_assoc V.val,Units.mul_inv,
    mul_one,mul_assoc,Units.mul_inv,mul_one]

theorem conjugate_step {P : GL I R} {U : M} (hp : P.val = 1 + π^l • U)
    (hsq : a+r ≤ l+l) {V W : GL I R} {B A : M}
    (hw : readM π (a+r) (W.val * V⁻¹.val) = readM π (a+r) (1 + π^l • B))
    (he : π^l • (cob V U + B) = π^a • A) :
    readM π (a+r) ((P*W*P⁻¹).val * V⁻¹.val) = readM π (a+r) (1 + π^a • A) := by
  let f := principalAdicMk π (a+r)
  let g := GeneralLinearGroup.map (n := I) f
  have ht : f (π^l) * f (π^l) = 0 := by
    rw [← map_mul,← pow_add]
    exact scalar_zero.mpr (pow_dvd_pow _ hsq)
  have hP : (g P).val = 1 + f (π^l) • f.mapMatrix U := by
    change f.mapMatrix P.val = _
    rw [hp,map_add,map_one,map_smul_matrix]
  have hW : (g W).val * (g V)⁻¹.val = 1 + f (π^l) • f.mapMatrix B := by
    rw [← map_inv]
    change f.mapMatrix W.val * f.mapMatrix V⁻¹.val = _
    rw [← map_mul,show f.mapMatrix _ = _ from hw,map_add,map_one,map_smul_matrix]
  rw [← he]
  change f.mapMatrix _ = f.mapMatrix _
  rw [map_mul,map_add,map_one,map_smul_matrix,map_add,map_cob]
  change (g (P * W * P⁻¹)).val * (g (V⁻¹)).val = _
  rw [map_mul,map_mul,map_inv,map_inv]
  exact conjugate_relative ht hP hW

#print axioms conjugate_step
end NewProof.AuxTame
