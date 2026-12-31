module

public import FiniteFieldFrobeniusEndBasis433
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section


/-! Testing all scalar multiples detects each Frobenius coefficient
modulo an arbitrary target subspace. -/

noncomputable section

namespace LiftingAudit

set_option Elab.async false

variable (F : Type*) {k V : Type*} [Field F] [Fintype F] [Field k] [Finite k]
  [Algebra F k] [AddCommGroup V] [Module k V]

theorem finiteFieldFrobenius_coeff_mem433 (S : Submodule k V)
    (b : Fin (Module.finrank F k) → V)
    (h : ∀ x : k, (∑ i, x ^ (Fintype.card F ^ i.val) • b i) ∈ S) :
    ∀ i, b i ∈ S := by
  let q := S.mkQ
  have hz (x : k) : (∑ i, x ^ (Fintype.card F ^ i.val) • q (b i)) = 0 := by
    have hq : q (∑ i, x ^ (Fintype.card F ^ i.val) • b i) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (h x)
    simpa only [map_sum, map_smul] using hq
  intro i
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff k (q (b i))).mp
  intro l
  have hzero : (∑ j, l (q (b j)) • finiteFieldFrobeniusLinear433 F k j) = 0 := by
    ext x
    have hval := congrArg l (hz x)
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      finiteFieldFrobeniusLinear433_apply, map_sum, map_smul, map_zero,
      smul_eq_mul, mul_comm] using hval
  exact (linearIndependent_iff'.mp (finiteFieldFrobeniusLinear_independent433 F k))
    Finset.univ (fun j => l (q (b j))) hzero i (Finset.mem_univ i)

#print axioms finiteFieldFrobenius_coeff_mem433

end LiftingAudit
