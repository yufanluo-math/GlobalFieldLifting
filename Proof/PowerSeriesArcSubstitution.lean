module

public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open PowerSeries

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

variable {W k O T : Type*} [CommRing W] [Field k] [CommRing O] [CommRing T]
variable [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [UniformSpace k] [IsTopologicalRing k] [IsUniformAddGroup k]
variable [UniformSpace O] [IsTopologicalRing O] [IsUniformAddGroup O]
variable [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
variable [UniformSpace T] [IsTopologicalRing T] [IsUniformAddGroup T]
variable [CompleteSpace T] [T2Space T] [IsLinearTopology T T]

theorem eval_lifted_powerSeries_reduction (res : W →+* k) (ι : W →+* O) (ci : Continuous ι)
    (red : O →+* T) (cr : Continuous red) (sec : k →+* T) (cs : Continuous sec)
    (coeff : red.comp ι = sec.comp res) (t : O) (ht : IsTopologicallyNilpotent t)
    (h : PowerSeries W) :
    red (PowerSeries.eval₂ ι t h) = PowerSeries.eval₂ sec (red t) (PowerSeries.map res h) := by
  have hp := PowerSeries.comp_eval₂ ci ht cr
  have he := congrFun hp h
  change red (PowerSeries.eval₂ ι t h) = PowerSeries.eval₂ (red.comp ι) (red t) h at he
  rw [he, coeff]
  have cc : Continuous (sec.comp res) := coeff ▸ cr.comp ci
  rw [PowerSeries.eval₂_eq_tsum cc (ht.map cr), PowerSeries.eval₂_eq_tsum cs (ht.map cr)]
  simp only [RingHom.comp_apply, PowerSeries.coeff_map]

/-- Lift a single formal arc coordinate coefficientwise, keeping a given
initial power of the parameter. Evaluation of the lift reduces to
evaluation of the special-fibre arc coordinate in the common quotient. -/
theorem lift_arc_coordinate_with_initial_power (res : W →+* k) (sr : Function.Surjective res)
    (ι : W →+* O) (ci : Continuous ι)
    (red : O →+* T) (cr : Continuous red) (sec : k →+* T) (cs : Continuous sec)
    (coeff : red.comp ι = sec.comp res)
    (t : O) (ht : IsTopologicallyNilpotent t)
    (g : PowerSeries k) (d : ℕ) (hg : PowerSeries.X ^ d ∣ g) :
    ∃ a : O, a ∈ Ideal.span ({t ^ d} : Set O) ∧
      red a = PowerSeries.eval₂ sec (red t) g := by
  obtain ⟨g₀, hg₀⟩ := hg
  obtain ⟨h₀, hlift⟩ := PowerSeries.map_surjective res sr g₀
  let h : PowerSeries W := PowerSeries.X ^ d * h₀
  have hm : PowerSeries.map res h = g := by
    rw [show h = PowerSeries.X ^ d * h₀ from rfl, map_mul, map_pow, PowerSeries.map_X, hlift, hg₀]
  let a := PowerSeries.eval₂ ι t h
  refine ⟨a, ?_, ?_⟩
  · change PowerSeries.eval₂ ι t (PowerSeries.X ^ d * h₀) ∈ Ideal.span ({t ^ d} : Set O)
    rw [← PowerSeries.coe_eval₂Hom ci ht, map_mul, map_pow, PowerSeries.coe_eval₂Hom ci ht, PowerSeries.eval₂_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [show a = PowerSeries.eval₂ ι t h from rfl,
      eval_lifted_powerSeries_reduction res ι ci red cr sec cs coeff t ht, hm]

/-- When the special-fibre series starts at an exact order, its
coefficientwise lift can retain a unit leading coefficient after
substitution. This gives the exact depth comparison before Hensel. -/
theorem lift_arc_coordinate_at_exact_order
    (res : W →+* k) [IsLocalHom res] (sr : Function.Surjective res)
    (ι : W →+* O) (ci : Continuous ι)
    (red : O →+* T) (cr : Continuous red) (sec : k →+* T) (cs : Continuous sec)
    (coeff : red.comp ι = sec.comp res)
    (t : O) (ht : IsTopologicallyNilpotent t)
    (g : PowerSeries k) (hg : g ≠ 0) :
    ∃ u : O, IsUnit u ∧ red (t ^ g.order.toNat * u) = PowerSeries.eval₂ sec (red t) g := by
  obtain ⟨h₀, hlift⟩ := PowerSeries.map_surjective res sr (PowerSeries.divXPowOrder g)
  have hc := congrArg (PowerSeries.constantCoeff (R := k)) hlift
  change res (PowerSeries.constantCoeff h₀) = PowerSeries.constantCoeff (PowerSeries.divXPowOrder g) at hc
  have hv : IsUnit (res (PowerSeries.constantCoeff h₀)) := by
    rw [hc]
    exact isUnit_iff_ne_zero.mpr
      (fun hz => hg (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hz))
  have hu := PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_map_iff res _).mp hv)
  let ev := PowerSeries.eval₂Hom ci ht
  refine ⟨ev h₀, hu.map ev, ?_⟩
  have he : t ^ g.order.toNat * ev h₀ = ev (PowerSeries.X ^ g.order.toNat * h₀) := by
    rw [map_mul, map_pow]
    change t ^ g.order.toNat * ev h₀ = (PowerSeries.eval₂Hom ci ht PowerSeries.X) ^ g.order.toNat * ev h₀
    rw [PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  rw [he]
  change red (PowerSeries.eval₂Hom ci ht (PowerSeries.X ^ g.order.toNat * h₀)) = _
  rw [PowerSeries.coe_eval₂Hom, eval_lifted_powerSeries_reduction res ι ci red cr sec cs coeff t ht,
    map_mul, map_pow, PowerSeries.map_X, hlift, PowerSeries.X_pow_order_mul_divXPowOrder]

#print axioms eval_lifted_powerSeries_reduction
#print axioms lift_arc_coordinate_with_initial_power
#print axioms lift_arc_coordinate_at_exact_order

end LiftingCharZero.PadicFixedDeterminant
