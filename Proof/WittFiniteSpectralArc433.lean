module

public import WittSpectralCoefficients433
public import WittCyclotomicAnalyticChart433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Topology

namespace LiftingAudit

open Filter MvPowerSeries LiftingCharZero.PadicFixedDeterminant

universe u w

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p]
variable (E : Type w) [Field E] [CharZero E] [Algebra (wittBaseField p k) E]
  [Module.Finite (wittBaseField p k) E]
variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]

local notation "W" => WittVector p k
local notation "Eᵥ" => WittFiniteSpectralCarrier433 p k E
local notation "O" => ultrametricIntegralRing433 Eᵥ
local notation "res" => (WittVector.constantCoeff : W →+* k)
local notation "inc" => wittFiniteExtension_integerMap433 p k E

variable [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
variable [IsUniformAddGroup (WittVector p k)]
variable [UniformSpace k] [DiscreteTopology k]
variable [IsTopologicalRing k] [IsUniformAddGroup k] [CompleteSpace k]
variable [IsLinearTopology k k] [IsLinearTopology kᵐᵒᵖ k]

/-- A transverse arc gives an exact point and an analytic chart over the
spectral unit ball of an actual finite extension of the Witt fraction field.
Both the coefficient map and the analytic norm are the canonical ones
specified by the two algebra maps and the adic norm of the Witt ring. -/
theorem actual_witt_finite_spectral_arc433
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) (n : ℕ)
    (ζ : Eᵥ) (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (arc : (σ ⊕ τ) → PowerSeries k) (arcZero : ∀ i, PowerSeries.constantCoeff (arc i) = 0)
    (f : σ → MvPowerSeries (σ ⊕ τ) W) (arcSolves : ∀ j, eval₂ (PowerSeries.C.comp res) arc (f j) = 0)
    (hΔ : eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f) ≠ 0)
    (depth : 2 * (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat ≤ n) :
    ∃ (π : O) (x : σ → O) (c : τ → O),
      (π : Eᵥ) = ζ - 1 ∧
      (∀ j, eval₂ inc (Sum.elim x c) (f j) = 0) ∧
      (∀ j, Sum.elim x c j ∈ Ideal.span ({π} : Set O)) ∧
      ‖eval₂ inc (Sum.elim x c) (formalSelectedJacobianDet f)‖ =
        ‖π‖ ^ (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat ∧
      let aE : (σ ⊕ τ) → Eᵥ := fun j => ((Sum.elim x c j : O) : Eᵥ)
      let F (z : (σ ⊕ τ) → Eᵥ) (j : σ) := fieldFormalEvaluation
          (MvPowerSeries.map ((ultrametricIntegralRing433 Eᵥ).subtype.comp inc) (f j)) z
      let free (z : (σ ⊕ τ) → Eᵥ) (j : τ) := z (Sum.inr j)
      ∃ chart : (τ → Eᵥ) → ((σ ⊕ τ) → Eᵥ),
        AnalyticAt Eᵥ chart (free aE) ∧ chart (free aE) = aE ∧
        (∀ᶠ y in 𝓝 (free aE), F (chart y) = 0 ∧ free (chart y) = y) ∧
        (∀ᶠ z in 𝓝 aE, F z = 0 → chart (free z) = z) :=
  exact_witt_point_and_analytic_chart_cyclotomic433 hW n ζ hζ
    (wittFiniteExtension_norm_prime_lt_one433 p k E) inc
    (wittFiniteExtension_integerMap_continuous433 p k E hW)
    arc arcZero f arcSolves hΔ depth

#print axioms actual_witt_finite_spectral_arc433

end LiftingAudit
