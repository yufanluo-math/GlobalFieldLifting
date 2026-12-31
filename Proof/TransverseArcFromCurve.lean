module

public import LocalCurveQuotient
public import FiniteArcConstants

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open IsLocalRing

set_option maxHeartbeats 2100000

/-- The exact normalization-and-completion statement used after choosing
an actual one-dimensional complete local domain quotient. -/
def CompleteCurveNormalization (p : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite (ResidueField R)] [CharP R p],
    ringKrullDim R = 1 →
      ∃ (k : Type) (_ : Field k) (_ : Finite k) (f : R →+* PowerSeries k),
        Function.Injective f ∧ IsLocalHom f ∧ f.Finite

private theorem exists_coefficient_compatible_arc {p : ℕ} [Fact p.Prime]
    {k A l : Type} [Field k] [Finite k] [CharP k p] [CommRing A] [Algebra k A]
    [Field l] [Finite l] (ψ : A →+* PowerSeries l) (g : A) (hψ : ψ g ≠ 0)
    [IsLocalHom ψ] :
    ∃ (_ : Algebra k l) (φ : A →ₐ[k] PowerSeries l), IsLocalHom φ.toRingHom ∧ φ g ≠ 0 := by
  let c : k →+* PowerSeries l := ψ.comp (algebraMap k A)
  let coeff : k →+* l := PowerSeries.constantCoeff.comp c
  let : Algebra k l := coeff.toAlgebra
  refine ⟨inferInstance, ⟨ψ, fun x => ?_⟩, inferInstance, hψ⟩
  rw [PowerSeries.algebraMap_apply]
  change c x = PowerSeries.C (coeff x)
  exact DFunLike.congr_fun (ringHom_finiteField_powerSeries_eq_constant (p := p) c) x

/-- A nonzero element of a complete local special-fibre domain with finite
residue survives on a pointed formal arc over a finite coefficient-field
extension. The arc respects the provided algebra structure on the source. -/
theorem exists_transverse_arc_of_complete_curve_normalization {p : ℕ} [Fact p.Prime]
    (curve : CompleteCurveNormalization p)
    {k A : Type} [Field k] [Finite k] [CharP k p] [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra k A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    [Finite (ResidueField A)] [CharP A p] (g : A) (hg : g ≠ 0) :
    ∃ (l : Type) (_ : Field l) (_ : Finite l) (_ : Algebra k l) (φ : A →ₐ[k] PowerSeries l),
      IsLocalHom φ.toRingHom ∧ φ g ≠ 0 := by
  classical
  by_cases hm : g ∈ maximalIdeal A
  · obtain ⟨q, hq, hnot, -, hdim⟩ := exists_one_dimensional_quotient_avoiding g hg hm
    let B := A ⧸ q
    let Q := Ideal.Quotient.mk q
    have hQ : Function.Surjective Q := Ideal.Quotient.mk_surjective
    let : IsLocalRing B := IsLocalRing.of_surjective' Q hQ
    let : IsLocalHom Q := IsLocalHom.of_surjective Q hQ
    obtain ⟨hComplete, hFinite⟩ := complete_local_quotient_finite_residue q
    let : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
    obtain ⟨l, _, _, ν, hinj, hloc, -⟩ := curve B hdim
    let ψ := ν.comp Q
    have hψ : ψ g ≠ 0 := by
      intro hzero
      apply hnot (Ideal.Quotient.eq_zero_iff_mem.mp (hinj (hzero.trans (map_zero ν).symm)))
    have : IsLocalHom ψ := RingHom.isLocalHom_comp ν Q
    obtain ⟨hAlg, φ, hφloc, hφg⟩ := exists_coefficient_compatible_arc (p := p) (k := k) ψ g hψ
    exact ⟨l, inferInstance, inferInstance, hAlg, φ, hφloc, hφg⟩
  · let ψ := PowerSeries.C.comp (residue A)
    have hψ : ψ g ≠ 0 := by
      intro hzero
      apply hm
      exact (residue_eq_zero_iff g).mp (PowerSeries.C_injective (hzero.trans (map_zero _).symm))
    have : IsLocalHom ψ := RingHom.isLocalHom_comp _ _
    obtain ⟨hAlg, φ, hφloc, hφg⟩ := exists_coefficient_compatible_arc (p := p) (k := k) ψ g hψ
    exact ⟨ResidueField A, inferInstance, inferInstance, hAlg, φ, hφloc, hφg⟩

#print axioms exists_transverse_arc_of_complete_curve_normalization

end LiftingCharZero.FormalArc
