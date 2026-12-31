module

public import TheActualWittCyclotomicAlgebraIsADiscreteValuationRing433
public import TheIntegralClosureForTheChosenCyclotomicPowerBasis433
public import WittExtensionAdic433

@[expose] public section


noncomputable section
namespace LiftingAudit
open IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped IntermediateField
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

variable (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Finite k] [CharP k p]
  [Field E] [Algebra (wittBaseField p k) E]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "O" z:max => shiftedCyclotomicCoefficientAlgebra433 W E z
local notation "π" z:max => shiftedCyclotomicCoordinate433 W E z

/-- The chosen coefficient algebra is complete for the actual uniformizer
ideal, via the integral closure in the same original simple subfield. -/
theorem theActualWittCyclotomicAlgebraIsCompleteForItsUniformizer433
    (z : E) (s : ℕ) (root : IsPrimitiveRoot z (p^(s+1))) :
    letI : Algebra W E := wittAlgebraOfExtension p k E
    IsAdicComplete (Ideal.span ({π z} : Set (O z))) (O z) := by
  letI : Algebra W E := wittAlgebraOfExtension p k E
  letI : CharZero F := wittFraction_charZero433 p k
  letI : SMul W F := Algebra.toSMul
  letI : IsScalarTower W F E := IsScalarTower.of_algebraMap_eq' rfl
  let a := z - 1
  let L := F⟮a⟯
  have hz : IsIntegral F z :=
    IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos _) (root.pow_eq_one.symm ▸ isIntegral_one)
  have ha : IsIntegral F a := hz.sub isIntegral_one
  letI : Module.Finite F L := (IntermediateField.adjoin.powerBasis ha).finite
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  letI : Algebra W L := IntermediateField.algebra' (R' := W) L
  let A := ↥(integralClosure W L)
  letI : Algebra W L := wittAlgebraOfExtension p k L
  letI : IsLocalRing A := (wittFiniteExtension_integerEquiv433 p k L).symm.isLocalRing
  have completeA : IsAdicComplete (maximalIdeal A) A :=
    wittFiniteExtension_isAdicComplete433 p k L
  have shifted : IsPrimitiveRoot (a + 1) (p^(s+1)) := by simpa only [a, sub_add_cancel] using root
  obtain ⟨e, _⟩ :=
    theCyclotomicIntegersEmbedAsTheAlgebraOfTheSameCoordinate433
      (K := F) a ha p s (WittVector.irreducible (k := k) p).prime shifted
  let er : A ≃+* O z := e.toRingEquiv
  obtain ⟨loc, maxO, _⟩ :=
    theChosenWittCyclotomicAlgebraHasItsOriginalResidueAndUniformizer433 p k E z s root
  letI := loc
  rw [← maxO, ← IsLocalRing.map_ringEquiv_maximalIdeal er]
  exact (IsAdicComplete.congr_ringEquiv (maximalIdeal A) er).2 completeA

#print axioms theActualWittCyclotomicAlgebraIsCompleteForItsUniformizer433
end LiftingAudit
