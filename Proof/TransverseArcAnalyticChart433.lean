module

public import LiftFormalArcPoint
public import SelectedFormalHenselChart433
public import IntegralPrincipalIdealNorm

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

set_option maxHeartbeats 4500000

variable {σ τ K W k : Type*} [Fintype σ] [DecidableEq σ]
variable [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CommRing W] [Field k]
variable [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [UniformSpace k] [IsTopologicalRing k] [IsUniformAddGroup k]
variable [CompleteSpace k] [T2Space k] [IsLinearTopology k k] [IsLinearTopology kᵐᵒᵖ k]

local notation "O" => ultrametricIntegralRing433 K

/-- Changing coefficients commutes with taking the actual selected formal
Jacobian determinant. -/
theorem map_formalSelectedJacobianDet {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : σ → MvPowerSeries (σ ⊕ τ) A) :
    MvPowerSeries.map φ (formalSelectedJacobianDet f) =
      formalSelectedJacobianDet (fun j => MvPowerSeries.map φ (f j)) := by
  unfold formalSelectedJacobianDet
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  exact (formalPartialDerivative_map φ (.inl i) (f j)).symm

variable [Fintype τ]

/-- An actual transverse special-fibre arc and a compatible truncation of
sufficient depth give an exact point and a local analytic chart of the
specified mixed-characteristic equations. -/
theorem exact_point_and_analytic_chart_from_transverse_arc433
    (π : O) (e : ℕ)
    [qU : UniformSpace (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [@IsTopologicalRing (O ⧸ Ideal.span ({π ^ e} : Set O)) qU.toTopologicalSpace _]
    [IsUniformAddGroup (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [CompleteSpace (O ⧸ Ideal.span ({π ^ e} : Set O))]
    [@T2Space (O ⧸ Ideal.span ({π ^ e} : Set O)) qU.toTopologicalSpace]
    [@IsLinearTopology (O ⧸ Ideal.span ({π ^ e} : Set O)) (O ⧸ Ideal.span ({π ^ e} : Set O))
      _ _ _ qU.toTopologicalSpace]
    (hπpos : 0 < ‖π‖) (hπsmall : ‖π‖ < 1)
    (redCont : @Continuous O _ _ qU.toTopologicalSpace (Ideal.Quotient.mk (Ideal.span ({π ^ e} : Set O))))
    (res : W →+* k) [IsLocalHom res] (surj : Function.Surjective res)
    (inc : W →+* O) (cinc : Continuous inc) (sec : k →+* (O ⧸ Ideal.span ({π ^ e} : Set O)))
    (csec : @Continuous k _ _ qU.toTopologicalSpace sec)
    (base : (Ideal.Quotient.mk (Ideal.span ({π ^ e} : Set O))).comp inc = sec.comp res)
    (arc : (σ ⊕ τ) → PowerSeries k) (arcZero : ∀ i, PowerSeries.constantCoeff (arc i) = 0)
    (ck : Continuous (PowerSeries.C.comp res))
    (f : σ → MvPowerSeries (σ ⊕ τ) W) (arcSolves : ∀ j, eval₂ (PowerSeries.C.comp res) arc (f j) = 0)
    (hΔ : eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f) ≠ 0)
    (depth : 2 * (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat < e) :
    ∃ (x : σ → O) (c : τ → O),
      (∀ j, eval₂ inc (Sum.elim x c) (f j) = 0) ∧
      (∀ j, Sum.elim x c j ∈ Ideal.span ({π} : Set O)) ∧
      ‖eval₂ inc (Sum.elim x c) (formalSelectedJacobianDet f)‖ =
        ‖π‖ ^ (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat ∧
      let aK : (σ ⊕ τ) → K := fun j => ((Sum.elim x c j : O) : K)
      let F (z : (σ ⊕ τ) → K) (j : σ) :=
        fieldFormalEvaluation
          (MvPowerSeries.map ((ultrametricIntegralRing433 K).subtype.comp inc) (f j)) z
      let free (z : (σ ⊕ τ) → K) (j : τ) := z (Sum.inr j)
      ∃ chart : (τ → K) → ((σ ⊕ τ) → K),
        AnalyticAt K chart (free aK) ∧ chart (free aK) = aK ∧
        (∀ᶠ y in 𝓝 (free aK), F (chart y) = 0 ∧ free (chart y) = y) ∧
        (∀ᶠ z in 𝓝 aK, F z = 0 → chart (free z) = z) := by
  let : TopologicalSpace (O ⧸ Ideal.span ({π ^ e} : Set O)) := qU.toTopologicalSpace
  have ht : IsTopologicallyNilpotent π :=
    (hasEval_of_norm_lt_one (fun _ : Unit => π) (fun _ => hπsmall)).hpow ()
  have htm : π ∈ IsLocalRing.maximalIdeal O :=
    (mem_integral_maximalIdeal_iff_norm_lt_one π).mpr hπsmall
  let m := (eval₂ (PowerSeries.C.comp res) arc (formalSelectedJacobianDet f)).order.toNat
  have hme : m < e := by change 2 * m < e at depth; omega
  obtain ⟨a, ha, haπ, hfa, u, hu, hJ⟩ := lift_geometric_arc_with_jacobian_depth π e ht htm
    redCont res surj inc cinc sec csec base arc arcZero ck f arcSolves (formalSelectedJacobianDet f) hΔ hme
  have haSmall (j : σ ⊕ τ) : ‖a j‖ < 1 :=
    ((mem_integral_span_singleton_iff_norm_le π (a j)).mp (haπ j)).trans_lt hπsmall
  let b : σ → O := fun i => a (.inl i)
  let c : τ → O := fun i => a (.inr i)
  have heq : Sum.elim b c = a := by funext j; cases j <;> rfl
  let P j := MvPowerSeries.map inc (f j)
  have happ (j : σ) : eval₂ (RingHom.id O) (Sum.elim b c) (P j) ∈ Ideal.span ({π ^ e} : Set O) := by
    rw [heq, eval₂_map_of_continuous inc cinc a ha]
    exact hfa j
  have hminor : eval₂ (RingHom.id O) (Sum.elim b c) (formalSelectedJacobianDet P) = π ^ m * u := by
    rw [heq, ← map_formalSelectedJacobianDet inc f, eval₂_map_of_continuous inc cinc a ha]
    exact hJ
  obtain ⟨x, hx, hz, hnorm, chart, hchart, hchart0, hright, hleft, _⟩ :=
    exact_formal_point_and_analytic_chart_of_depth433 P b c
      (fun i => haSmall (.inl i)) (fun i => haSmall (.inr i)) π hπpos hπsmall e m depth happ u hu hminor
  have hmem (j : σ ⊕ τ) : Sum.elim x c j ∈ Ideal.span ({π} : Set O) := by
    cases j with
    | inr j => exact haπ (.inr j)
    | inl j =>
      apply mem_integral_span_singleton_of_sub_bound π (b j) (x j) (haπ (.inl j))
      calc
        ‖x j - b j‖ ≤ ‖integralPoint x - integralPoint b‖ :=
          norm_le_pi_norm (integralPoint x - integralPoint b) j
        _ ≤ ‖π‖ ^ (e - m) := hx
        _ ≤ ‖π‖ := by
          have hpow : 1 ≤ e - m := by omega
          exact (pow_le_pow_of_le_one hπpos.le hπsmall.le hpow).trans_eq (pow_one _)
  have hxEval : HasEval (Sum.elim x c) := hasEval_of_norm_lt_one _ fun j =>
    ((mem_integral_span_singleton_iff_norm_le π _).mp (hmem j)).trans_lt hπsmall
  refine ⟨x, c, fun j => ?_, hmem, ?_, chart, hchart, hchart0, ?_, ?_⟩
  · rw [← eval₂_map_of_continuous inc cinc _ hxEval]
    exact hz j
  · rw [← eval₂_map_of_continuous inc cinc _ hxEval, map_formalSelectedJacobianDet]
    exact hnorm
  · simpa only [P, MvPowerSeries.map_map] using hright
  · simpa only [P, MvPowerSeries.map_map] using hleft

#print axioms map_formalSelectedJacobianDet
#print axioms exact_point_and_analytic_chart_from_transverse_arc433

end LiftingCharZero.PadicFixedDeterminant
