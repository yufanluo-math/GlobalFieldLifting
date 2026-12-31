module

public import OriginalNilpotentJordanDecomposition
public import TruncatedJordanSubstitution
public import NilpotentUnipotentPowers

@[expose] public section


noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Polynomial
open scoped DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Multiplication by `t` on the PID quotient is exactly multiplication
by the actual root of the truncated polynomial used in the matrix
calculation. -/
theorem truncatedPolynomialModule_X_smul (d : ℕ) (x : TruncatedPolynomialModule k d) :
    (show Truncated k d from (X : k[X]) • x) =
      truncatedRoot k d * (show Truncated k d from x) := by
  obtain ⟨f, rfl⟩ := (Submodule.mkQ_surjective (Submodule.span k[X] ({(X : k[X]) ^ d} : Set k[X]))) x
  change AdjoinRoot.mk ((X : k[X]) ^ d) (X * f) =
    AdjoinRoot.mk ((X : k[X]) ^ d) X * AdjoinRoot.mk ((X : k[X]) ^ d) f
  exact map_mul (AdjoinRoot.mk ((X : k[X]) ^ d)) _ _

/-- The exact action of the original nilpotent endomorphism on every
component of the PID decomposition. -/
theorem nilpotent_original_module_decomposition_intertwines (N : Module.End k V) {d : ℕ} (hN : N ^ d = 0) :
    ∃ (b : ℕ) (len : Fin b → ℕ)
      (e : Module.AEval' N ≃ₗ[k[X]] ⨁ i : Fin b, TruncatedPolynomialModule k (len i)),
      ∀ x : V, ∀ i : Fin b,
        (show Truncated k (len i) from e (Module.AEval.of k V N (N x)) i) =
          truncatedRoot k (len i) * (show Truncated k (len i) from e (Module.AEval.of k V N x) i) := by
  obtain ⟨b,len,⟨e⟩⟩ := nilpotent_original_module_decomposition N hN
  refine ⟨b,len,e,fun x i => ?_⟩
  have h := e.map_smul (X : k[X]) (Module.AEval.of k V N x)
  rw [Module.AEval.X_smul_of] at h
  have hi := congrArg (fun a : (⨁ j : Fin b, TruncatedPolynomialModule k (len j)) => a i) h
  exact hi.trans (truncatedPolynomialModule_X_smul (len i) _)

/-- A p-power order residual inertia matrix has nilpotent difference
from the identity. The proof applies also to a zero-dimensional
matrix algebra. -/
theorem residual_p_power_is_unipotent {A : Type*} [Ring A] [Algebra k A]
    {p m : ℕ} [CharP k p] (hp : p.Prime) (u : A) (hu : u ^ p ^ m = 1) :
    (u - 1) ^ p ^ m = 0 := by
  have hz : (p : A) = 0 := by
    rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero k p, map_zero]
  obtain ⟨a, ha⟩ := (Commute.one_left (u - 1)).exists_add_pow_prime_pow_eq hp m
  simp only [add_sub_cancel, hu, one_pow, hz, zero_mul, add_zero] at ha
  exact add_left_cancel (ha.symm.trans (add_zero (1 : A)).symm)

#print axioms truncatedPolynomialModule_X_smul
#print axioms nilpotent_original_module_decomposition_intertwines
#print axioms residual_p_power_is_unipotent

end LiftingCharZero.TameJordan
