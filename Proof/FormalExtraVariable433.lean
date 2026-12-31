module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open PowerSeries RingTheory.Sequence

set_option maxHeartbeats 2500000

/-- Finitely generated coefficient ideals commute with adjoining a
formal variable, for the actual power-series quotient map. -/
theorem powerSeries_ker_quotient_by_finite_coefficients {R J : Type*}
    [CommRing R] [Fintype J] (v : J → R) :
    let I := Ideal.span (Set.range v)
    RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) = I.map PowerSeries.C := by
  classical
  let I := Ideal.span (Set.range v)
  let q := Ideal.Quotient.mk I
  change RingHom.ker (PowerSeries.map q) = I.map PowerSeries.C
  refine le_antisymm (fun f hf => ?_) ?_
  · have hc (n : ℕ) : coeff n f ∈ I := by
      have hh := congrArg (coeff n) (RingHom.mem_ker.mp hf)
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (coeff n f) = 0
      simpa only [PowerSeries.coeff_map, map_zero] using hh
    have h (n : ℕ) : ∃ c : J → R, ∑ j, c j * v j = coeff n f :=
      Ideal.mem_span_range_iff_exists_fun.mp (hc n)
    let g (j : J) : PowerSeries R := PowerSeries.mk fun n => (h n).choose j
    have hsum : ∑ j, g j * PowerSeries.C (v j) = f := by
      ext n
      simpa only [map_sum, coeff_mul_C, g, coeff_mk] using (h n).choose_spec
    rw [← hsum]
    exact Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩))
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change PowerSeries.map q (PowerSeries.C x) = 0
    rw [PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- A prime special-fibre presentation stays prime on adjoining one
formal variable, and its actual quotient is the formal extension of
the original quotient. -/
theorem prime_fibre_after_adjoining_formal_variable {R J : Type*}
    [CommRing R] [Fintype J] (v : J → R) [(Ideal.span (Set.range v)).IsPrime] :
    let I := Ideal.span (Set.range v)
    (I.map PowerSeries.C).IsPrime ∧
      Nonempty ((PowerSeries R ⧸ I.map PowerSeries.C) ≃+* PowerSeries (R ⧸ I)) := by
  let I := Ideal.span (Set.range v)
  let q := Ideal.Quotient.mk I
  have h := powerSeries_ker_quotient_by_finite_coefficients v
  change RingHom.ker (PowerSeries.map q) = I.map PowerSeries.C at h
  change (I.map PowerSeries.C).IsPrime ∧
    Nonempty ((PowerSeries R ⧸ I.map PowerSeries.C) ≃+* PowerSeries (R ⧸ I))
  rw [← h]
  have hf : Function.Surjective (PowerSeries.map q) :=
    PowerSeries.map_surjective q Ideal.Quotient.mk_surjective
  exact ⟨RingHom.ker_isPrime _, ⟨RingHom.quotientKerEquivOfSurjective hf⟩⟩

/- Adapted from `FlatMvPowerSeries.lean` in the published fixed upstream
commit `40e56bab026552e089d7afcfeff08d2defb9c005`. -/
private theorem flat_coefficient_product (T : Type*) [CommRing T] [IsNoetherianRing T] (ι : Type*) :
    Module.Flat T (ι → T) := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x h
  let φ : (Fin l → T) →ₗ[T] T := Fintype.linearCombination T f
  have hφ : ∀ v : Fin l → T, φ v = ∑ i, f i * v i := by
    intro v
    simp [φ, Fintype.linearCombination_apply, mul_comm]
  have hfg : (LinearMap.ker φ).FG := IsNoetherian.noetherian _
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  have hx : ∀ t : ι, ∃ c : Fin k → T, ∑ j, c j • s j = fun i => x i t := by
    intro t
    have hm : (fun i => x i t) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, hφ]
      have := congrFun h t
      simpa [Finset.sum_apply] using this
    rw [← hs] at hm
    exact (Submodule.mem_span_range_iff_exists_fun T).1 hm
  choose c hc using hx
  refine ⟨k, fun i j => s j i, fun j t => c t j, ?_, ?_⟩
  · intro i
    funext t
    have := congrFun (hc t) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · intro j
    have hm : s j ∈ LinearMap.ker φ := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    rwa [LinearMap.mem_ker, hφ] at hm

/-- Adjoining a formal variable preserves a regular sequence over a
Noetherian local coefficient ring. -/
theorem regular_sequence_after_adjoining_formal_variable {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (rs : List R) (h : IsRegular R rs) :
    IsRegular (PowerSeries R) (rs.map (PowerSeries.C (R := R))) := by
  have : Module.Flat R (PowerSeries R) := flat_coefficient_product R (Unit →₀ ℕ)
  have : IsLocalHom (algebraMap R (PowerSeries R)) := by
    constructor
    intro a ha
    exact (PowerSeries.isUnit_iff_constantCoeff.mp ha)
  have : Module.FaithfullyFlat R (PowerSeries R) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact h.of_faithfullyFlat

/-- The additional variable in the formal Jacobian contributes a zero
column for an equation pulled back from the original variables. -/
theorem pderiv_extra_variable_eq_zero {R σ : Type*} [CommRing R]
    (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv (R := R) none ((MvPowerSeries.optionEquivLeft σ R).symm (PowerSeries.C f)) = 0 := by
  ext d
  rw [MvPowerSeries.coeff_pderiv, map_zero]
  let g := (MvPowerSeries.optionEquivLeft σ R).symm (PowerSeries.C f)
  let d' : Option σ →₀ ℕ := d + Finsupp.single none 1
  have hc := MvPowerSeries.coeff_coeff_optionEquivLeft g (d' none) d'.some
  rw [Finsupp.optionElim_some, show MvPowerSeries.optionEquivLeft σ R g = PowerSeries.C f from
    (MvPowerSeries.optionEquivLeft σ R).apply_symm_apply _] at hc
  have hp : d' none ≠ 0 := by simp [d']
  rw [PowerSeries.coeff_C, if_neg hp, map_zero] at hc
  change MvPowerSeries.coeff d' g * _ = 0
  rw [← hc, zero_mul]

/-- On adjoining a dummy formal variable, the old columns of the actual
Jacobian are obtained by applying the same constant inclusion as the equations. -/
theorem pderiv_original_variable_after_adjoining {R σ : Type*} [CommRing R]
    (f : MvPowerSeries σ R) (i : σ) :
    MvPowerSeries.pderiv (R := R) (some i) ((MvPowerSeries.optionEquivLeft σ R).symm (PowerSeries.C f)) =
      (MvPowerSeries.optionEquivLeft σ R).symm (PowerSeries.C (MvPowerSeries.pderiv (R := R) i f)) := by
  classical
  let E := MvPowerSeries.optionEquivLeft σ R
  let g := E.symm (PowerSeries.C f)
  apply E.injective
  change E (MvPowerSeries.pderiv (R := R) (some i) g) = E (E.symm (PowerSeries.C (MvPowerSeries.pderiv (R := R) i f)))
  rw [E.apply_symm_apply]
  ext n d
  rw [MvPowerSeries.coeff_coeff_optionEquivLeft, MvPowerSeries.coeff_pderiv]
  have hsplit : d.optionElim n + Finsupp.single (some i) 1 =
      (d + Finsupp.single i 1).optionElim n := by
    ext j
    cases j with
    | none => simp
    | some j => by_cases hij : i = j <;> simp [hij]
  have hcoeff := MvPowerSeries.coeff_coeff_optionEquivLeft g n (d + Finsupp.single i 1)
  rw [show E g = PowerSeries.C f from E.apply_symm_apply _, ← hsplit] at hcoeff
  rw [← hcoeff, Finsupp.optionElim_apply_some]
  by_cases hn : n = 0
  · subst n
    simp [PowerSeries.coeff_C, MvPowerSeries.coeff_pderiv]
  · simp [PowerSeries.coeff_C, hn]

#print axioms powerSeries_ker_quotient_by_finite_coefficients
#print axioms prime_fibre_after_adjoining_formal_variable
#print axioms regular_sequence_after_adjoining_formal_variable
#print axioms pderiv_extra_variable_eq_zero
#print axioms pderiv_original_variable_after_adjoining

end LiftingCharZero.PadicFixedDeterminant
