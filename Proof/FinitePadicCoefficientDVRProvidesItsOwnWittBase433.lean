module

public import ActualPadicCoefficientOrderHasTheSameResidueAsItsWittSubring433
public import FiniteCoefficientAdicComplete433
public import Mathlib.Topology.Algebra.UniformFilterBasis

@[expose] public section


noncomputable section

open scoped Padic
open IsLocalRing LiftingCharZero.PadicFixedDeterminant

namespace LiftingAudit.NumberField

variable (p : ℕ) [hp : Fact p.Prime]
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]

local notation "k" => ResidueField R
local notation "W" => WittVector p k
local notation "m" => maximalIdeal R

/-- The original finite DVR over the p-adic integers is complete in its own
maximal ideal and has finite residue field of characteristic p. -/
theorem finitePadicCoefficientDVRCompleteAndFiniteResidue433
    (hbase : Function.Injective (algebraMap ℤ_[p] R)) :
    IsAdicComplete m R ∧ Finite k ∧ CharP k p := by
  let z := algebraMap ℤ_[p] R
  have hint : z.IsIntegral := fun x => IsIntegral.of_finite _ x
  let : IsLocalHom z := hint.isLocalHom hbase
  let I := (maximalIdeal ℤ_[p]).map z
  have hI₁ : I ≤ m := map_maximalIdeal_le z
  have hI : I = Ideal.span {(p : R)} := by
    dsimp only [I, z]
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
  have hpm : (p : R) ∈ m := hI₁ (hI.symm ▸ Ideal.subset_span (Set.mem_singleton _))
  have hpn : (p : R) ≠ 0 := by
    intro h
    apply (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
    exact hbase (by simpa only [map_natCast, map_zero] using h)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible hpn hπ
  have hI₂ : m ^ e ≤ I := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hI,
      Ideal.span_singleton_eq_span_singleton.mpr he]
  let basis := I.ringFilterBasis
  let : UniformSpace R := basis.toAddGroupFilterBasis.uniformSpace
  let : IsUniformAddGroup R := basis.toAddGroupFilterBasis.isUniformAddGroup
  let : IsTopologicalRing R := basis.isTopologicalRing
  have hcomp : IsAdicComplete I R := finite_algebra_adicComplete_mapped_ideal433 (maximalIdeal ℤ_[p])
  have hk : Finite (ResidueField ℤ_[p]) := Finite.of_injective _ PadicInt.residueField.injective
  have hchar : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue R)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm)
  exact ⟨(isAdicComplete_cofinal_coefficient_ideals433 (show IsAdic I from rfl) hI₁ hI₂).mp hcomp,
    ResidueField.finite_of_finite hk, hchar⟩

/-- The same original finite p-adic DVR admits a finite coefficient algebra
over the actual Witt ring of its own residual field. Its original reduction
reads the original Witt coordinate, with no extra extension on the residue side. -/
theorem finitePadicCoefficientDVRProvidesItsOwnWittBase433
    (hbase : Function.Injective (algebraMap ℤ_[p] R)) :
    ∃ (_ : Finite k) (_ : CharP k p) (A : Algebra W R) (t : R),
      letI := A
      Module.Finite W R ∧ Function.Injective (algebraMap W R) ∧
      Function.Surjective (residue R) ∧
      (residue R).comp (algebraMap W R) = (WittVector.constantCoeff : W →+* k) ∧
      algebraMap W R (p : W) ∈ maximalIdeal R ∧
      RingHom.ker (residue R) = Ideal.span {t} := by
  obtain ⟨hc, hf, hp⟩ := finitePadicCoefficientDVRCompleteAndFiniteResidue433 p R hbase
  let : IsAdicComplete m R := hc
  let : Finite k := hf
  let : CharP k p := hp
  obtain ⟨A, t, hfin, _, hJ, hs, hr, hm, ht⟩ :=
    actualPadicCoefficientOrderHasTheSameResidueAsItsWittSubring433 p R hbase
  exact ⟨hf, hp, A, t, hfin, hJ, hs, hr, hm, ht⟩

#print axioms finitePadicCoefficientDVRCompleteAndFiniteResidue433
#print axioms finitePadicCoefficientDVRProvidesItsOwnWittBase433

end LiftingAudit.NumberField
