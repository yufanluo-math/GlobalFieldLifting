module

public import LiftSpecialFibrePresentation433
public import PrincipalPowerSeriesCompletion433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing MvPowerSeries

set_option maxHeartbeats 3300000

/-- A surjection of coefficient rings induces a surjection of actual
multivariate formal power series rings. -/
theorem powerSeries_map_surjective {O k σ : Type*} [CommRing O] [CommRing k]
    (r : O →+* k) (hr : Function.Surjective r) :
    Function.Surjective (MvPowerSeries.map (σ := σ) r) := by
  classical
  intro f
  let g : MvPowerSeries σ O := fun d => (hr (coeff d f)).choose
  refine ⟨g, ?_⟩
  ext d
  rw [coeff_map]
  exact (hr (coeff d f)).choose_spec

/-- For a flat complete local target, any finite formal presentation of
the special fibre lifts to a formal presentation over the original
coefficient ring. The equivalence is compatible with the given chosen
lifts of formal variables. -/
theorem lift_actual_flat_powerSeries_presentation
    {O k B σ ι : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing k] [CommRing B] [IsLocalRing B] [Algebra O B] [IsLocalHom (algebraMap O B)] [Module.Flat O B]
    [Finite σ]
    (r : O →+* k) (hr : Function.Surjective r) (π : O)
    (hπm : π ∈ maximalIdeal O) (hπreg : π ∈ nonZeroDivisors O)
    (hker : RingHom.ker r = Ideal.span {π})
    [IsAdicComplete (Ideal.span ({π} : Set O)) O] [IsHausdorff (maximalIdeal B) B]
    (f : MvPowerSeries σ O →ₐ[O] B)
    (g : MvPowerSeries σ k →+* B ⧸ Ideal.span ({algebraMap O B π} : Set B))
    (hg : Function.Surjective g)
    (comm : (Ideal.Quotient.mk (Ideal.span ({algebraMap O B π} : Set B))).comp f.toRingHom =
      g.comp (MvPowerSeries.map r))
    (Fbar : ι → MvPowerSeries σ k)
    (hFbar : RingHom.ker g = Ideal.span (Set.range Fbar)) :
    ∃ (F : ι → MvPowerSeries σ O)
      (e : (MvPowerSeries σ O ⧸ Ideal.span (Set.range F)) ≃ₐ[O] B),
      (∀ j, MvPowerSeries.map r (F j) = Fbar j) ∧
      ∀ x, e (Ideal.Quotient.mk _ x) = f x := by
  classical
  let A := MvPowerSeries σ O
  let p : A := MvPowerSeries.C π
  let I := Ideal.span ({p} : Set A)
  let s := Ideal.Quotient.mk (Ideal.span ({algebraMap O B π} : Set B))
  let red : A →+* MvPowerSeries σ k := MvPowerSeries.map r
  have hfp : f p = algebraMap O B π := f.commutes π
  have hp : p ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    change ¬ IsUnit (MvPowerSeries.C π : MvPowerSeries σ O)
    rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_C]
    rw [mem_maximalIdeal, mem_nonunits_iff] at hπm
    exact hπm
  have hpmap : I.map f.toRingHom = Ideal.span ({algebraMap O B π} : Set B) := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun t : B => Ideal.span ({t} : Set B)) hfp
  have hpzero : red p = 0 := by
    exact RingHom.mem_ker.mp ((ker_map_powerSeries_of_principal_ker (σ := σ) r π hker).symm ▸
      Ideal.mem_span_singleton_self p)
  have h₂ : I.map f.toRingHom ≤ maximalIdeal B := by
    rw [hpmap, Ideal.span_singleton_le_iff_mem]
    change π ∈ (maximalIdeal B).comap (algebraMap O B)
    rwa [maximalIdeal_comap]
  have hPre : IsPrecomplete I A := (powerSeries_adicComplete_constant_ideal (σ := σ) π).toIsPrecomplete
  have hHaus : IsHausdorff (I.map f.toRingHom) B := by
    refine ⟨fun b hb => IsHausdorff.haus' (I := maximalIdeal B) b (fun n => ?_)⟩
    apply (hb n).mono
    simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.pow_right_mono h₂ n
  have hred : Function.Surjective red := powerSeries_map_surjective r hr
  have hf : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := I) f.toRingHom
    rw [hpmap, comm]
    exact hg.comp hred
  have hh : (RingHom.ker f.toRingHom).map red = RingHom.ker g := by
    apply map_ker_eq_ker_special_fibre f.toRingHom hf red hred s g comm p
    · rw [Ideal.mk_ker]
      exact congrArg (fun t : B => Ideal.span ({t} : Set B)) hfp.symm
    · exact hpzero
  have hF (j : ι) : ∃ x, x ∈ RingHom.ker f.toRingHom ∧ red x = Fbar j := by
    apply (Ideal.mem_map_iff_of_surjective red hred).mp
    rw [hh, hFbar]
    exact Ideal.subset_span ⟨j, rfl⟩
  let F (j : ι) : A := (hF j).choose
  have hFred (j : ι) : red (F j) = Fbar j := (hF j).choose_spec.2
  have hRF (j : ι) : f (F j) = 0 := (hF j).choose_spec.1
  have hreg : Function.Injective (fun b : B => f p * b) := by
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hπreg
    simpa only [hfp, IsSMulRegular, Algebra.smul_def] using hreg
  have hrel : RingHom.ker f.toRingHom = Ideal.span (Set.range F) := by
    apply ker_eq_span_of_special_fibre_generators f.toRingHom red hred p hp
      (ker_map_powerSeries_of_principal_ker (σ := σ) r π hker) hreg F hRF
    rw [hh, hFbar]
    simp only [hFred]
  refine ⟨F, ?_⟩
  rw [← hrel]
  refine ⟨Ideal.quotientKerAlgEquivOfSurjective hf, hFred, fun x => ?_⟩
  exact RingHom.quotientKerEquivOfSurjective_apply_mk hf x

#print axioms powerSeries_map_surjective
#print axioms lift_actual_flat_powerSeries_presentation

end LiftingCharZero.PadicFixedDeterminant
