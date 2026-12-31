module

public import WittCoefficientSection433
public import TransverseArcAnalyticChart433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {k σ τ K : Type*}
variable [Field k] [Finite k] [CharP k p] [Fintype σ] [DecidableEq σ] [Fintype τ]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W" => WittVector p k
local notation "O" => ultrametricIntegralRing433 K
local notation "res" => (WittVector.constantCoeff : W →+* k)

variable [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
variable [IsUniformAddGroup (WittVector p k)]
variable [UniformSpace k] [DiscreteTopology k]
variable [IsTopologicalRing k] [IsUniformAddGroup k] [CompleteSpace k]
variable [IsLinearTopology k k] [IsLinearTopology kᵐᵒᵖ k]

/-- At a truncation killing `p`, an actual transverse arc for Witt
equations produces a point and chart for the same equations. The
coefficient section, surjectivity and residue continuity are derived
from the actual Witt-vector residue map. -/
theorem exact_witt_point_and_analytic_chart_from_transverse_arc433
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W)))
    (π : O) (e : ℕ)
    [qU : UniformSpace (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [@IsTopologicalRing (O ⧸ Ideal.span ({π ^ e} : Set O)) qU.toTopologicalSpace _]
    [IsUniformAddGroup (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [CompleteSpace (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [@T2Space (O ⧸ Ideal.span ({π ^ e} : Set O)) qU.toTopologicalSpace]
    [@IsLinearTopology (O ⧸ Ideal.span ({π ^ e} : Set O)) (O ⧸ Ideal.span ({π ^ e} : Set O))
      _ _ _ qU.toTopologicalSpace]
    (hπpos : 0 < ‖π‖) (hπsmall : ‖π‖ < 1)
    (hp : (p : O) ∈ Ideal.span ({π ^ e} : Set O))
    (redCont : @Continuous O _ _ qU.toTopologicalSpace (Ideal.Quotient.mk (Ideal.span ({π ^ e} : Set O))))
    (inc : W →+* O) (cinc : Continuous inc)
    (arc : (σ ⊕ τ) → PowerSeries k) (arcZero : ∀ i, PowerSeries.constantCoeff (arc i) = 0)
    (f : σ → MvPowerSeries (σ ⊕ τ) W) (arcSolves : ∀ j, eval₂ (PowerSeries.C.comp res) arc (f j) = 0)
    (hΔ : eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f) ≠ 0)
    (depth : 2 * (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat < e) :
    ∃ (x : σ → O) (c : τ → O),
      (∀ j, eval₂ inc (Sum.elim x c) (f j) = 0) ∧
      (∀ j, Sum.elim x c j ∈ Ideal.span ({π} : Set O)) ∧
      ‖eval₂ inc (Sum.elim x c) (formalSelectedJacobianDet f)‖ =
        ‖π‖ ^ (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat ∧
      let aK : (σ ⊕ τ) → K := fun j => ((Sum.elim x c j : O) : K)
      let F (z : (σ ⊕ τ) → K) (j : σ) := fieldFormalEvaluation
          (MvPowerSeries.map ((ultrametricIntegralRing433 K).subtype.comp inc) (f j)) z
      let free (z : (σ ⊕ τ) → K) (j : τ) := z (Sum.inr j)
      ∃ chart : (τ → K) → ((σ ⊕ τ) → K),
        AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
        (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
        (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z) := by
  let : TopologicalSpace (O ⧸ Ideal.span ({π ^ e} : Set O)) := qU.toTopologicalSpace
  let : IsLocalHom res := ⟨fun x h => WittVector.isUnit_of_coeff_zero_ne_zero x (isUnit_iff_ne_zero.mp h)⟩
  obtain ⟨sec, hsec⟩ := actual_witt_coefficient_section433 inc (Ideal.span ({π ^ e} : Set O)) hp
  have hc : Continuous (PowerSeries.C.comp res) :=
    PowerSeries.WithPiTopology.continuous_C.comp (actual_witt_residue_continuous433 hW)
  exact exact_point_and_analytic_chart_from_transverse_arc433 π e hπpos hπsmall redCont res
    (WittVector.constantCoeff_surjective p) inc cinc sec continuous_of_discreteTopology hsec
    arc arcZero hc f arcSolves hΔ depth

#print axioms exact_witt_point_and_analytic_chart_from_transverse_arc433

end LiftingCharZero.PadicFixedDeterminant
