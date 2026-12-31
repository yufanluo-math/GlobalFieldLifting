module

public import FormalArcApproximation
public import PowerSeriesArcSubstitution
public import UniformizerDepthComparison
public import Mathlib.RingTheory.MvPowerSeries.LinearTopology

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
local instance (priority := 2000) arcQuotientTopology :
    TopologicalSpace (O ⧸ Ideal.span ({t ^ e} : Set O)) :=
  (‹UniformSpace (O ⧸ Ideal.span ({t ^ e} : Set O))›).toTopologicalSpace
variable [IsTopologicalRing (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [IsUniformAddGroup (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [CompleteSpace (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [T2Space (O ⧸ Ideal.span ({t ^ e} : Set O))]
variable [IsLinearTopology (O ⧸ Ideal.span ({t ^ e} : Set O)) (O ⧸ Ideal.span ({t ^ e} : Set O))]

/-- Evaluate a formal function along the actual mixed-characteristic
arc coordinates. Its exact depth equals the order of its nonzero formal
special-fibre evaluation when that order is below the reduction depth.
This can be applied to a specified formal Jacobian minor. -/
theorem mixed_evaluation_exact_depth_of_arc
    (ht : IsTopologicallyNilpotent t) (htm : t ∈ IsLocalRing.maximalIdeal O)
    (redCont : Continuous (Ideal.Quotient.mk I))
    (res : W →+* k) [IsLocalHom res] (surj : Function.Surjective res)
    (inc : W →+* O) (cinc : Continuous inc) (sec : k →+* T) (csec : Continuous sec)
    (base : (Ideal.Quotient.mk I).comp inc = sec.comp res)
    (a : σ → O) (ha : HasEval a)
    (arc : σ → PowerSeries k) (harc : HasEval arc)
    (ck : Continuous ((PowerSeries.C).comp res))
    (coords : ∀ i, Ideal.Quotient.mk I (a i) = PowerSeries.eval₂ sec (Ideal.Quotient.mk I t) (arc i))
    (Δ : MvPowerSeries σ W)
    (hΔ : eval₂ ((PowerSeries.C).comp res) arc Δ ≠ 0)
    (depth : (eval₂ ((PowerSeries.C).comp res) arc Δ).order.toNat < e) :
    ∃ u : O, IsUnit u ∧ eval₂ inc a Δ = t ^ (eval₂ ((PowerSeries.C).comp res) arc Δ).order.toNat * u := by
  let red := Ideal.Quotient.mk I
  have htbar : PowerSeries.HasEval (red t) := ht.map redCont
  let cut : PowerSeries k →+* T := PowerSeries.eval₂Hom csec htbar
  have ccut : Continuous cut := by
    change Continuous (PowerSeries.eval₂Hom csec htbar)
    rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ csec htbar
  let : IsLinearTopology (PowerSeries k) (PowerSeries k) :=
    inferInstanceAs (IsLinearTopology (MvPowerSeries Unit k) (MvPowerSeries Unit k))
  let g := eval₂ ((PowerSeries.C).comp res) arc Δ
  have hcoeff : red.comp inc = cut.comp ((PowerSeries.C).comp res) := by
    rw [base]
    apply RingHom.ext
    intro x
    change sec (res x) = PowerSeries.eval₂Hom csec htbar (PowerSeries.C (res x))
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  have hcoords (i : σ) : red (a i) = cut (arc i) := by
    change red (a i) = PowerSeries.eval₂Hom csec htbar (arc i)
    rw [PowerSeries.coe_eval₂Hom]
    exact coords i
  have he : red (eval₂ inc a Δ) = cut g :=
    compare_formal_arc_evaluations Δ inc a cinc ha ((PowerSeries.C).comp res) arc ck harc
      red cut redCont ccut hcoeff hcoords
  obtain ⟨u, hu, huRed⟩ := lift_arc_coordinate_at_exact_order res surj inc cinc red redCont sec csec
    base t ht g hΔ
  have hu' : red (t ^ g.order.toNat * u) = cut g := by
    change red (t ^ g.order.toNat * u) = PowerSeries.eval₂Hom csec htbar g
    rw [PowerSeries.coe_eval₂Hom]
    exact huRed
  have hsub : eval₂ inc a Δ - t ^ g.order.toNat * u ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change red (eval₂ inc a Δ - t ^ g.order.toNat * u) = 0
    rw [map_sub, he, hu', sub_self]
  exact exact_uniformizer_depth_of_perturbation htm hu rfl depth hsub

#print axioms mixed_evaluation_exact_depth_of_arc

end LiftingCharZero.PadicFixedDeterminant
