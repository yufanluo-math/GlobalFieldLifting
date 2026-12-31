module

public import CompleteCurveNormalizationCore

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open IsLocalRing

set_option maxHeartbeats 2100000

/- The DVR power-series comparison and the coefficient-field existence argument are adapted
from the published upstream sources `ExistsRingEquivPowerSeriesOfComplete.lean` and
`CurveNorm.lean` at commit 40e56bab026552e089d7afcfeff08d2defb9c005. -/

/-- A complete DVR with a chosen coefficient field is the actual
one-variable power series ring over that field. -/
theorem completeDVR_powerSeries_equiv {k O : Type*} [Field k] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (ι : k →+* O)
    (hι : Function.Surjective ((residue O).comp ι)) :
    ∃ e : PowerSeries k ≃+* O, ∀ a, e (PowerSeries.C a) = ι a := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ev, hev⟩ := exists_algHom_powerSeries_apply_X_of_isAdicComplete
    (maximalIdeal O) (π := π) (by rw [hπ.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self π)
  let ψ : PowerSeries k →+* O := (ev : PowerSeries O →+* O).comp (PowerSeries.map ι)
  have hX : ψ PowerSeries.X = π := by simp [ψ, hev]
  have hC : ∀ a, ψ (PowerSeries.C a) = ι a := fun a => by
    simpa [ψ] using ev.commutes (ι a)
  have hmap : (Ideal.span {(PowerSeries.X : PowerSeries k)}).map ψ = maximalIdeal O := by
    rw [Ideal.map_span, Set.image_singleton, hX, hπ.maximalIdeal_eq]
  have hH : IsHausdorff ((Ideal.span {(PowerSeries.X : PowerSeries k)}).map ψ) O := by
    rw [hmap]; infer_instance
  have hs : Function.Surjective ψ := by
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span {PowerSeries.X}) ψ ?_
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := hι (residue O y)
    refine ⟨PowerSeries.C a, ?_⟩
    rw [RingHom.comp_apply, hC, Ideal.Quotient.eq, hmap]
    exact Ideal.Quotient.eq.mp ha
  have hi : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    obtain ⟨n, u, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 (PowerSeries.X_irreducible (R := k))
    rw [map_mul, map_pow, (u.isUnit.map _).mul_right_eq_zero, hX] at ha
    exact hπ.ne_zero (eq_zero_of_pow_eq_zero ha)
  exact ⟨RingEquiv.ofBijective ψ ⟨hi, hs⟩, hC⟩

/-- A finite residue field of an equal-characteristic complete local ring
admits a ring section obtained by formal étaleness over the prime field. -/
theorem complete_local_finite_coefficient_field {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    (p : ℕ) [Fact p.Prime] [CharP A p] :
    ∃ ι : ResidueField A →+* A, (residue A).comp ι = RingHom.id _ := by
  let : Algebra (ZMod p) A := ZMod.algebra A p
  have : Algebra.FormallySmooth (ZMod p) (ResidueField A) := by
    have : Module.Finite (ZMod p) (ResidueField A) := Module.Finite.of_finite
    have : Algebra.FormallyEtale (ZMod p) (ResidueField A) :=
      Algebra.FormallyEtale.of_isSeparable _ _
    infer_instance
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (R := ZMod p) (A := ResidueField A) (I := maximalIdeal A)
    (AlgHom.id (ZMod p) (ResidueField A))
  exact ⟨g.toRingHom, RingHom.ext fun y => AlgHom.congr_fun hg y⟩

/-- The normalization of a one-dimensional complete local domain, with its
finite residue field, furnishes a finite injective local homomorphism into
the actual power series ring over that residue field. -/
theorem complete_curve_powerSeries {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hR : ringKrullDim R = 1) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (f : R →+* PowerSeries k),
      Function.Injective f ∧ IsLocalHom f ∧ f.Finite := by
  obtain ⟨A, _, _, _, f, hc, hfin, hinj, hloc, hf⟩ := curveDVR (R := R) p hR
  have : CharP A p := charP_of_injective_ringHom hinj p
  obtain ⟨ι, hι⟩ := complete_local_finite_coefficient_field (A := A) p
  obtain ⟨e, -⟩ := completeDVR_powerSeries_equiv ι (fun y => ⟨y, DFunLike.congr_fun hι y⟩)
  refine ⟨ResidueField A, inferInstance, hfin, (e.symm : A →+* PowerSeries _).comp f,
    e.symm.injective.comp hinj, ?_, ?_⟩
  · have : IsLocalHom (e.symm : A →+* PowerSeries (ResidueField A)) :=
      isLocalHom_equiv e.symm |>.1 |> fun h => ⟨h⟩
    exact RingHom.isLocalHom_comp _ _
  · exact (RingHom.Finite.of_surjective _ e.symm.surjective).comp hf

#print axioms completeDVR_powerSeries_equiv
#print axioms complete_local_finite_coefficient_field
#print axioms complete_curve_powerSeries

end LiftingCharZero.FormalArc
