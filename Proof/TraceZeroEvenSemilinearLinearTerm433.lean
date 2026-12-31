module

public import FiniteFieldLinearFrobeniusCoefficient433
public import TraceZeroRootTangentAnnihilator433

@[expose] public section


/-! A linear root path and a quadratic centralizer path give the linear
trace test on the actual scalar quotient. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

theorem traceZeroEvenSemilinearLinearTerm433 {m : ℕ}
    (i₀ : I) (hm : 2 ≤ m) (hcard : m + 2 < Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m)
    (B : sl →ₛₗ[τ] Q) (N D : sl) (C : Fin 3 → sl)
    (hTest : ∀ t : k, quotientScalarsEquivTraceDual i₀ (B (N + t • D))
      (∑ j, t ^ (j : Fin 3).val • C j) = 0) :
    quotientScalarsEquivTraceDual i₀ (B N) (C 1) = 0 := by
  let e := quotientScalarsEquivTraceDual (R := k) i₀
  apply finiteFieldLinearFrobeniusCoefficient433 hm hcard
    (fun j => e (B N) (C j)) (fun j => e (B D) (C j))
  intro t
  have ht : e (B (N + t • D)) (∑ j, t ^ (j : Fin 3).val • C j) = 0 := hTest t
  rw [map_add, map_smulₛₗ, hτ, map_add, map_smul] at ht
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, pow_add, mul_assoc, mul_add, Finset.sum_add_distrib, mul_left_comm] using ht

#print axioms traceZeroEvenSemilinearLinearTerm433

end LiftingAudit
