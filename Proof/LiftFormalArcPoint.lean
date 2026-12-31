module

public import FormalArcJacobianDepth
public import Mathlib.Order.Filter.Cofinite

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

variable {σ W k O : Type*} [CommRing W] [Field k] [CommRing O] [IsLocalRing O]
variable [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [UniformSpace k] [IsTopologicalRing k] [IsUniformAddGroup k]
variable [CompleteSpace k] [T2Space k] [IsLinearTopology k k] [IsLinearTopology kᵐᵒᵖ k]
variable [UniformSpace O] [IsTopologicalRing O] [IsUniformAddGroup O]
variable [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
variable (t : O) (e : ℕ)

local notation "I" => Ideal.span ({t ^ e} : Set O)
local notation "T" => O ⧸ Ideal.span ({t ^ e} : Set O)

variable [UniformSpace (O ⧸ Ideal.span ({t ^ e} : Set O))]
local instance (priority := 2000) liftArcQuotientTopology :
    TopologicalSpace (O ⧸ Ideal.span ({t ^ e} : Set O)) :=
  (‹UniformSpace (O ⧸ Ideal.span ({t ^ e} : Set O))›).toTopologicalSpace
variable [IsTopologicalRing (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [IsUniformAddGroup (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [CompleteSpace (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [T2Space (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [IsLinearTopology (O ⧸ Ideal.span ({t ^ e} : Set O)) (O ⧸ Ideal.span ({t ^ e} : Set O))]

/-- A specified special-fibre formal arc produces lifted coordinates
lying in the uniformizer ideal, approximate equations modulo ramification
depth, and the exact order of a specified nonzero Jacobian evaluation. -/
theorem lift_geometric_arc_with_jacobian_depth [Finite σ] {J : Type*}
    (ht : IsTopologicallyNilpotent t) (htm : t ∈ IsLocalRing.maximalIdeal O)
    (redCont : Continuous (Ideal.Quotient.mk I))
    (res : W →+* k) [IsLocalHom res] (surj : Function.Surjective res)
    (inc : W →+* O) (cinc : Continuous inc) (sec : k →+* T) (csec : Continuous sec)
    (base : (Ideal.Quotient.mk I).comp inc = sec.comp res)
    (arc : σ → PowerSeries k) (arcZero : ∀ i, PowerSeries.constantCoeff (arc i) = 0)
    (ck : Continuous ((PowerSeries.C).comp res))
    (f : J → MvPowerSeries σ W) (arcSolves : ∀ j, eval₂ ((PowerSeries.C).comp res) arc (f j) = 0)
    (Δ : MvPowerSeries σ W)
    (hΔ : eval₂ ((PowerSeries.C).comp res) arc Δ ≠ 0)
    (depth : (eval₂ ((PowerSeries.C).comp res) arc Δ).order.toNat < e) :
    ∃ a : σ → O, HasEval a ∧ (∀ i, a i ∈ Ideal.span ({t} : Set O)) ∧
      (∀ j, eval₂ inc a (f j) ∈ I) ∧
        ∃ u : O, IsUnit u ∧ eval₂ inc a Δ = t ^ (eval₂ ((PowerSeries.C).comp res) arc Δ).order.toNat * u := by
  let : IsLinearTopology (PowerSeries k) (PowerSeries k) :=
    inferInstanceAs (IsLinearTopology (MvPowerSeries Unit k) (MvPowerSeries Unit k))
  let red := Ideal.Quotient.mk I
  have htbar : IsTopologicallyNilpotent (red t) := ht.map redCont
  let cut : PowerSeries k →+* T := PowerSeries.eval₂Hom csec htbar
  have ccut : Continuous cut := by
    change Continuous (PowerSeries.eval₂Hom csec htbar)
    rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ csec htbar
  have harc : HasEval arc := by
    refine ⟨fun i => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (arcZero i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  have hExist (i : σ) :
      ∃ aᵢ : O, aᵢ ∈ Ideal.span ({t} : Set O) ∧
        red aᵢ = PowerSeries.eval₂ sec (red t) (arc i) := by
    have hdiv : PowerSeries.X ^ (1 : ℕ) ∣ arc i := by
      rw [pow_one, PowerSeries.X_dvd_iff]
      exact arcZero i
    simpa only [pow_one] using
      lift_arc_coordinate_with_initial_power res surj inc cinc red redCont sec csec base t ht (arc i) 1 hdiv
  choose a ha₁ ha₂ using hExist
  have ha : HasEval a := by
    refine ⟨?_, ?_⟩
    · intro i
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (ha₁ i)
      rw [hz]
      exact ht.mul_right z
    · rw [Filter.cofinite_eq_bot]
      exact Filter.tendsto_bot
  have hcoeff : red.comp inc = cut.comp ((PowerSeries.C).comp res) := by
    rw [base]
    apply RingHom.ext
    intro x
    change sec (res x) = PowerSeries.eval₂Hom csec htbar (PowerSeries.C (res x))
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  have hcoords (i : σ) : red (a i) = cut (arc i) := by
    change red (a i) = PowerSeries.eval₂Hom csec htbar (arc i)
    rw [PowerSeries.coe_eval₂Hom]
    exact ha₂ i
  refine ⟨a, ha, ha₁, ?_, ?_⟩
  · intro j
    exact lifted_arc_vanishes_mod_ideal (f j) inc a cinc ha ((PowerSeries.C).comp res) arc ck harc
      I cut redCont ccut hcoeff hcoords (arcSolves j)
  · exact mixed_evaluation_exact_depth_of_arc t e ht htm redCont res surj inc cinc sec csec base
      a ha arc harc ck ha₂ Δ hΔ depth

#print axioms lift_geometric_arc_with_jacobian_depth

end LiftingCharZero.PadicFixedDeterminant
