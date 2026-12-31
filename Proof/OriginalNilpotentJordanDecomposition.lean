module

public import Mathlib.Algebra.Module.PID
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section


noncomputable section
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Polynomial
open scoped DirectSum

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The literal polynomial quotient underlying the truncated block,
with its usual module structure over the original polynomial ring. -/
abbrev TruncatedPolynomialModule (k : Type*) [Field k] (d : ℕ) :=
  k[X] ⧸ Submodule.span k[X] ({(X : k[X]) ^ d} : Set k[X])

/-- The `k[t]`-module for the actual original nilpotent endomorphism
decomposes into its literal truncated polynomial blocks. Multiplication
by `t` on the left is the original endomorphism itself. -/
theorem nilpotent_original_module_decomposition (N : Module.End k V) {d : ℕ} (hN : N ^ d = 0) :
    ∃ (b : ℕ) (len : Fin b → ℕ),
      Nonempty (Module.AEval' N ≃ₗ[k[X]] ⨁ i : Fin b, TruncatedPolynomialModule k (len i)) := by
  have hT : Module.IsTorsion' (Module.AEval' N) (Submonoid.powers (X : k[X])) :=
    (Submodule.isTorsion'_powers_iff (X : k[X])).mpr fun x => ⟨d, by
      apply (Module.AEval.of k V N).symm.injective
      rw [Module.AEval.of_symm_smul, map_pow, aeval_X, hN, zero_smul, map_zero]⟩
  exact Module.torsion_by_prime_power_decomposition irreducible_X hT

#print axioms nilpotent_original_module_decomposition

end LiftingCharZero.TameJordan
