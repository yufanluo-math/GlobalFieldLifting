module

public import PrincipalIntegralMatrixDepth433
public import PrincipalAdicMatrixKernel
public import Mathlib.GroupTheory.PGroup

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {O I H : Type*} [CommRing O] [Fintype I] [DecidableEq I]
    (π : O) (p : ℕ) [CharP (PrincipalAdicQuotient π 1) p]
local notation "red" n:arg => principalIntegralMatrixLevel433 (ι:=I) π n

/-- Each p-th power raises a positive congruence level of an integral
matrix by at least one. This uses the actual residual characteristic. -/
theorem originalResidualIdentityMatrixPowerAdvancesOneIntegralLevel433
    (m : ℕ) (pos : 1≤m) (A : GL I O) (one : (red m) A=1) :
    (red (m+1)) (A^p)=1 := by
  obtain ⟨X,hX⟩ := (principalMatrixExp_range π m 1 pos ((red (m+1)) A)).2
    ((principalIntegralMatrixLevel_reduce433 π (Nat.le_add_right m 1) A).trans one)
  have hpow : X^p=1 := by
    apply Multiplicative.toAdd.injective
    change p • X.toAdd=0
    ext i j
    change p • X.toAdd i j=0
    rw [nsmul_eq_mul,CharP.cast_eq_zero,zero_mul]
  rw [map_pow,←hX,←map_pow,hpow,map_one]

/-- The matrix reduction of every subgroup of the original residual kernel
is a p-group. No rank, determinant or parity restriction is used. -/
theorem theFiniteCongruenceImagesOfTheResiduallyTrivialLocalGroupArePGroups433
    [Group H] (σ : H →* GL I O) (triv : ∀ g, (red 1) (σ g)=1) (m : ℕ) :
    IsPGroup p (((red (m+1)).comp σ).range) := by
  have power (g : H) (k : ℕ) : (red (k+1)) ((σ g)^(p^k))=1 := by
    induction k with
    | zero => simpa using triv g
    | succ k ih =>
      rw [pow_succ p k,pow_mul]
      exact originalResidualIdentityMatrixPowerAdvancesOneIntegralLevel433 π p (k+1) (by omega) _ ih
  intro g
  obtain ⟨x,hx⟩ := g.property
  refine ⟨m,Subtype.ext ?_⟩
  change g.val^(p^m)=1
  rw [←hx]
  exact (map_pow (red (m+1)) (σ x) _).symm.trans (power x m)
#print axioms originalResidualIdentityMatrixPowerAdvancesOneIntegralLevel433
#print axioms theFiniteCongruenceImagesOfTheResiduallyTrivialLocalGroupArePGroups433
end LiftingAudit
