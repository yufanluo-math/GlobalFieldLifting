module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.AdicCompletion.Completeness

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Topology

namespace LiftingCharZero.FormalArc

open IsLocalRing MvPowerSeries Filter

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000

variable {σ R : Type*} [Finite σ] [CommRing R]

/-- The degree truncation error belongs to the actual power of the ideal of
variables. This proof uses the comparison with the completed polynomial ring. -/
theorem truncTotal_error_mem_variable_ideal_power (f : MvPowerSeries σ R) (n : ℕ) :
    f - (f.truncTotal n : MvPowerSeries σ R) ∈
      ((MvPolynomial.idealOfVars σ R).map MvPolynomial.coeToMvPowerSeries.ringHom) ^ n := by
  classical
  let P := MvPolynomial σ R
  let I := MvPolynomial.idealOfVars σ R
  let E := MvPowerSeries.toAdicCompletionAlgEquiv σ R
  have hI : I.FG := Submodule.fg_span (Set.finite_range (MvPolynomial.X (R := R) (σ := σ)))
  let d := f - (f.truncTotal n : MvPowerSeries σ R)
  have hval : (E d).val n = 0 := by
    change (E (f - (f.truncTotal n : MvPowerSeries σ R))).val n = 0
    rw [map_sub]
    change (E f).val n - (E (f.truncTotal n : MvPowerSeries σ R)).val n = 0
    rw [MvPowerSeries.toAdicCompletionAlgEquiv_apply, MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal,
      MvPowerSeries.toAdicCompletionAlgEquiv_apply, MvPowerSeries.toAdicCompletion_coe,
      AdicCompletion.of_apply]
    exact sub_self _
  have hE : E d ∈ (I ^ n • ⊤ : Submodule P (AdicCompletion I P)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker]
    exact hval
  have hm := Submodule.mem_map_of_mem (f := E.symm.toLinearMap) hE
  rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr E.symm.surjective] at hm
  rw [Ideal.smul_top_eq_map, Ideal.map_pow] at hm
  change E.symm (E d) ∈ _ at hm
  rw [E.symm_apply_apply] at hm
  exact hm

section Evaluation

variable {k l : Type*} [Field k] [Field l]
variable [UniformSpace k] [DiscreteTopology k] [IsTopologicalRing k] [IsUniformAddGroup k]
variable [UniformSpace l] [DiscreteTopology l] [IsTopologicalRing l] [IsUniformAddGroup l]
variable [CompleteSpace l] [IsLinearTopology l l] [IsLinearTopology lᵐᵒᵖ l]

/-- A local formal arc on a power-series presentation is given by the
actual evaluation at the images of its variables. -/
theorem local_ringHom_eq_eval_of_constants
    (ι : k →+* l) (F : MvPowerSeries σ k →+* PowerSeries l) [IsLocalHom F]
    (hC : ∀ a, F (MvPowerSeries.C a) = PowerSeries.C (ι a)) :
    ∀ f, F f = eval₂ (PowerSeries.C.comp ι) (fun i => F (MvPowerSeries.X i)) f := by
  classical
  let O := PowerSeries l
  let v (i : σ) := F (MvPowerSeries.X i)
  let c := PowerSeries.C.comp ι
  have hC' : Continuous c := continuous_of_discreteTopology
  have hX (i : σ) : MvPowerSeries.X i ∈ maximalIdeal (MvPowerSeries σ k) := by
    simp [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  have hvm (i : σ) : v i ∈ maximalIdeal O := by
    change F (MvPowerSeries.X i) ∈ maximalIdeal O
    rw [← Ideal.mem_comap, maximalIdeal_comap F]
    exact hX i
  have hc0 (i : σ) : PowerSeries.constantCoeff (v i) = 0 := by
    have h := hvm i
    rwa [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
      isUnit_iff_ne_zero, not_not] at h
  have hv : HasEval v := by
    refine ⟨fun i => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hc0 i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  let E := eval₂Hom hC' hv
  have hEv (i : σ) : E (MvPowerSeries.X i) = v i := by rw [coe_eval₂Hom, eval₂_X]
  have hpoly : F.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      E.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC, E, coe_eval₂Hom, eval₂_C, c]
    · intro i
      simpa using (hEv i).symm
  let I := (MvPolynomial.idealOfVars σ k).map MvPolynomial.coeToMvPowerSeries.ringHom
  have hImap (G : MvPowerSeries σ k →+* O) (hG : ∀ i, G (MvPowerSeries.X i) ∈ maximalIdeal O) :
      I.map G ≤ maximalIdeal O := by
    dsimp only [I]
    rw [Ideal.map_map, MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa using hG i
  have hpow (f : MvPowerSeries σ k) (n : ℕ) : F f - E f ∈ maximalIdeal O ^ n := by
    let d := f - (f.truncTotal n : MvPowerSeries σ k)
    have hd : d ∈ I ^ n := truncTotal_error_mem_variable_ideal_power f n
    have hf : F d ∈ maximalIdeal O ^ n := by
      have h := Ideal.mem_map_of_mem F hd
      rw [Ideal.map_pow] at h
      exact Ideal.pow_right_mono (hImap F hvm) n h
    have he : E d ∈ maximalIdeal O ^ n := by
      have h := Ideal.mem_map_of_mem E hd
      rw [Ideal.map_pow] at h
      exact Ideal.pow_right_mono (hImap E (fun i => hEv i ▸ hvm i)) n h
    have hp : F (f.truncTotal n : MvPowerSeries σ k) = E (f.truncTotal n : MvPowerSeries σ k) :=
      DFunLike.congr_fun hpoly (f.truncTotal n)
    have hdiff : F f - E f = F d - E d := by simp [d, hp]
    exact hdiff ▸ Ideal.sub_mem _ hf he
  have hHaus : IsHausdorff (maximalIdeal O) O := inferInstance
  intro f
  have heq : F f - E f = 0 := by
    refine IsHausdorff.haus' (I := maximalIdeal O) _ (fun n => ?_)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hpow f n
  rw [← coe_eval₂Hom hC' hv]
  exact sub_eq_zero.mp heq

end Evaluation

#print axioms truncTotal_error_mem_variable_ideal_power
#print axioms local_ringHom_eq_eval_of_constants

end LiftingCharZero.FormalArc
