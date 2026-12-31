module

public import FormalFrobeniusFiberBasis433
public import FrobeniusLocalResidue433
public import FrobeniusTargetIdealLength433
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing RingTheory.Sequence

/-- The residue field of the prime formal localization still has the
coefficient field's exponential characteristic. -/
theorem formalLocalizationResidueExpChar433 {k σ : Type*} [Field k]
    {p : ℕ} [ExpChar k p] (P : Ideal (MvPowerSeries σ k)) [P.IsPrime] :
    ExpChar (ResidueField (Localization.AtPrime P)) p := by
  let T := Localization.AtPrime P
  let f : k →+* ResidueField T :=
    (residue T).comp ((algebraMap (MvPowerSeries σ k) T).comp MvPowerSeries.C)
  exact expChar_of_injective_ringHom f.injective p

/-- Comparing the two lengths of the same Frobenius residue fibre gives the
product of the target length and the length of its residue field with the
actual Frobenius scalar action. The list generates the maximal ideal in
the actual prime localization. -/
theorem formalFrobeniusFiberLengthBalance433 {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {p : ℕ} [ExpChar k p] [PerfectRing k p]
    (hp : p ≠ 0) (P : Ideal (MvPowerSeries σ k)) [P.IsPrime]
    (rs : List (Localization.AtPrime P)) (hr : IsRegular (Localization.AtPrime P) rs)
    (hmax : Ideal.ofList rs = maximalIdeal (Localization.AtPrime P)) :
    let K := ResidueField (Localization.AtPrime P)
    letI : ExpChar K p := formalLocalizationResidueExpChar433 P
    (p : ℕ∞) ^ Fintype.card σ =
      (p : ℕ∞) ^ rs.length * Module.length K (FrobeniusTarget433 K p) := by
  let T := Localization.AtPrime P
  let U := FrobeniusTarget433 T p
  let K := ResidueField T
  let : ExpChar T p := formalLocalizationExpChar433 P
  let : ExpChar K p := formalLocalizationResidueExpChar433 P
  let Q := U ⧸ (maximalIdeal T).map (algebraMap T U)
  change (p : ℕ∞) ^ Fintype.card σ =
    (p : ℕ∞) ^ rs.length * Module.length K (FrobeniusTarget433 K p)
  calc
    _ = Module.length T Q := (formalFrobeniusFiberSourceLength433 hp P).symm
    _ = Module.length U Q * Module.length K (ResidueField U) :=
      IsLocalRing.length_restrictScalars T U Q
    _ = _ := by
      rw [frobeniusTarget_length_mapped_maximalIdeal433 rs hr hmax, frobeniusResidue_length_eq433]

#print axioms formalLocalizationResidueExpChar433
#print axioms formalFrobeniusFiberLengthBalance433

end LiftingCharZero.PadicFixedDeterminant
