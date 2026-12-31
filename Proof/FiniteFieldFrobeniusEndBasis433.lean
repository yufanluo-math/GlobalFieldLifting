module
public import Mathlib

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

@[expose] public section


/-! The Frobenius powers form the upper-field basis of all lower-field
linear scalar maps used in the root-tangency decomposition. -/

noncomputable section

namespace LiftingAudit

open FiniteField

set_option Elab.async false

variable (F k : Type*) [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]

abbrev finiteFieldFrobeniusLinear433 (i : Fin (Module.finrank F k)) : k →ₗ[F] k :=
  (frobeniusAlgHom F k ^ i.val).toLinearMap

omit [Finite k] in
theorem finiteFieldFrobeniusLinear433_apply (i : Fin (Module.finrank F k)) (a : k) :
    finiteFieldFrobeniusLinear433 F k i a = a ^ (Fintype.card F ^ i.val) := by
  change (frobeniusAlgHom F k ^ i.val) a = _
  simp only [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]

theorem finiteFieldFrobeniusLinear_independent433 :
    LinearIndependent k (finiteFieldFrobeniusLinear433 F k) := by
  exact (linearIndependent_algHom_toLinearMap F k k).comp
    (fun i : Fin (Module.finrank F k) => frobeniusAlgHom F k ^ i.val)
    (bijective_frobeniusAlgHom_pow F k).injective

def finiteFieldFrobeniusEndBasis433 :
    Module.Basis (Fin (Module.finrank F k)) k (k →ₗ[F] k) :=
  basisOfLinearIndependentOfCardEqFinrank' (finiteFieldFrobeniusLinear433 F k)
    (finiteFieldFrobeniusLinear_independent433 F k)
    (by rw [Fintype.card_fin, Module.finrank_linearMap_self])

theorem finiteFieldFrobeniusEndBasis433_apply (i : Fin (Module.finrank F k)) :
    finiteFieldFrobeniusEndBasis433 F k i = finiteFieldFrobeniusLinear433 F k i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank'
    (finiteFieldFrobeniusLinear433 F k) _ _) i

theorem finiteFieldFrobenius_expansion433 (f : k →ₗ[F] k) (x : k) :
    f x = ∑ i, (finiteFieldFrobeniusEndBasis433 F k).repr f i *
      x ^ (Fintype.card F ^ i.val) := by
  have h := congrArg (fun g : k →ₗ[F] k => g x) ((finiteFieldFrobeniusEndBasis433 F k).sum_repr f)
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    finiteFieldFrobeniusEndBasis433_apply, finiteFieldFrobeniusLinear433_apply] using h.symm

#print axioms finiteFieldFrobeniusEndBasis433_apply
#print axioms finiteFieldFrobenius_expansion433

end LiftingAudit
