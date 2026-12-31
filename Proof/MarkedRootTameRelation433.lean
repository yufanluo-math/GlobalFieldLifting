module

public import MarkedRootIntegralFrame433

@[expose] public section


/-! The elementary unipotent on the integral conjugated root line and
the exact Frobenius, inertia and determinant identities. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix
set_option Elab.async false
set_option maxHeartbeats 900000
variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

theorem frame_mul (P T : GL I O) (A : Matrix I I O) : frame (P*T) A=frame P (frame T A) := by
  change (P*T).val*A*((P*T)⁻¹).val=P.val*(T.val*A*(T⁻¹).val)*(P⁻¹).val
  simp [mul_assoc]

theorem root_square_zero (i j : I) (hij : i≠j) (P : GL I O) :
    frame P (root O i j)*frame P (root O i j)=0 := by
  rw [←map_mul]
  have h : root O i j*root O i j=0 := Matrix.single_mul_single_of_ne (1:O) i j i hij.symm 1
  rw [h,map_zero]

variable (N : Matrix I I O) (hN : N*N=0)
def unipotent (y : O) : GL I O where
  val := 1+y • N
  inv := 1-y • N
  val_inv := by rw [mul_sub,mul_one,add_mul,one_mul,smul_mul_smul_comm,hN,smul_zero,add_zero,add_sub_cancel_right]
  inv_val := by rw [mul_add,mul_one,sub_mul,one_mul,smul_mul_smul_comm,hN,smul_zero,sub_zero,sub_add_cancel]

theorem unipotent_add (x y : O) : unipotent N hN (x+y)=unipotent N hN x*unipotent N hN y := by
  apply Units.ext
  change 1+(x+y) • N=(1+x • N)*(1+y • N)
  rw [add_smul,mul_add,mul_one,add_mul,one_mul,smul_mul_smul_comm,hN,smul_zero,add_zero,add_assoc]

theorem unipotent_pow (y : O) (n : ℕ) : unipotent N hN y^n=unipotent N hN ((n:O)*y) := by
  induction n with
  | zero => apply Units.ext; simp [unipotent]
  | succ n ih =>
    rw [pow_succ,ih,←unipotent_add,Nat.cast_succ,add_mul,one_mul]

theorem unipotent_residue (π y : O) (hy : π∣y) :
    GeneralLinearGroup.map (principalAdicMk π 1) (unipotent N hN y)=1 := by
  have hr : principalAdicMk π 1 y=0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((principalAdic_mem_pow_iff π).mpr (by simpa using hy))
  apply Units.ext
  change (principalAdicMk π 1).mapMatrix (1+y • N)=1
  rw [map_add,map_one,map_smul,hr,zero_smul,add_zero]

theorem matrix_relations (q : ℕ) (Z X₀ : GL I O) (hz : Commute Z.val N)
    (hdet : GeneralLinearGroup.det Z=1) (hX : frame X₀ N=(q:O) • N) (y : O) :
    (Z*X₀)*unipotent N hN y*(Z*X₀)⁻¹=unipotent N hN y^q ∧
      GeneralLinearGroup.det (Z*X₀)=GeneralLinearGroup.det X₀ := by
  have fixed : frame Z N=N := by
    change Z.val*N*(Z⁻¹).val=N
    rw [hz.eq,mul_assoc,Units.mul_inv, mul_one]
  refine ⟨Units.ext ?_,by rw [map_mul,hdet,one_mul]⟩
  rw [unipotent_pow]
  change frame (Z*X₀) (1+y • N)=1+((q:O)*y) • N
  rw [map_add,map_one,frame_smul,frame_mul,hX,frame_smul,fixed,smul_smul,mul_comm y]

#print axioms root_square_zero
#print axioms unipotent_residue
#print axioms matrix_relations
end LiftingAudit.MarkedRoot
