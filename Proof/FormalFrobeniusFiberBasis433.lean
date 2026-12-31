module

public import FrobeniusLocalizedBasis433
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing

/-- The residue fibre of a finite free algebra has source length equal to
the cardinality of the basis. The quotient is by the actual extended ideal. -/
theorem residueFiberLengthOfBasis433 {R A ι : Type*}
    [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A) :
    Module.length R (A ⧸ (maximalIdeal R).map (algebraMap R A)) = Fintype.card ι := by
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  let : Module.Free R A := Module.Free.of_basis b
  let : Module.Finite R A := Module.Finite.of_basis b
  let basis := IsLocalRing.basisQuotient b
  have hQ : Module.Finite (R ⧸ maximalIdeal R) (A ⧸ (maximalIdeal R).map (algebraMap R A)) :=
    Module.Finite.of_basis basis
  let : Module.Finite (R ⧸ maximalIdeal R) (A ⧸ (maximalIdeal R).map (algebraMap R A)) := hQ
  rw [Module.length_eq_of_surjective (R := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective,
    Module.length_eq_finrank, Module.finrank_eq_card_basis basis]

/-- The actual prime localization has the same exponential characteristic
as the coefficient field. -/
theorem formalLocalizationExpChar433 {k σ : Type*} [Field k]
    {p : ℕ} [ExpChar k p] (P : Ideal (MvPowerSeries σ k)) [P.IsPrime] :
    ExpChar (Localization.AtPrime P) p := by
  let : ExpChar (MvPowerSeries σ k) p :=
    expChar_of_injective_ringHom
      (MvPowerSeries.C_injective : Function.Injective
        (MvPowerSeries.C : k →+* MvPowerSeries σ k)) p
  exact expChar_of_injective_ringHom
    (IsLocalization.injective (S := Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors) p

/-- Over the localization at the actual prime, the Frobenius fibre has
length `p ^ card σ` with the scalars from the source local ring. -/
theorem formalFrobeniusFiberSourceLength433 {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {p : ℕ} [ExpChar k p] [PerfectRing k p]
    (hp : p ≠ 0) (P : Ideal (MvPowerSeries σ k)) [P.IsPrime] :
    let T := Localization.AtPrime P
    let U := FrobeniusTarget433 T p
    letI : ExpChar T p := formalLocalizationExpChar433 P
    Module.length T (U ⧸ (maximalIdeal T).map (algebraMap T U)) =
      (p : ℕ∞) ^ Fintype.card σ := by
  let : ExpChar (MvPowerSeries σ k) p :=
    expChar_of_injective_ringHom
      (MvPowerSeries.C_injective : Function.Injective
        (MvPowerSeries.C : k →+* MvPowerSeries σ k)) p
  let : ExpChar (Localization.AtPrime P) p := formalLocalizationExpChar433 P
  let b := frobeniusLocalizedBasis433 (L := Localization.AtPrime P) P.primeCompl hp
    (formalFrobeniusBasis433 (k := k) (σ := σ) hp)
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using residueFiberLengthOfBasis433 b

#print axioms residueFiberLengthOfBasis433
#print axioms formalLocalizationExpChar433
#print axioms formalFrobeniusFiberSourceLength433

end LiftingCharZero.PadicFixedDeterminant
