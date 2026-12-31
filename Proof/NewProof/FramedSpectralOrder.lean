module

public import SpectralUnitBallAdic433
public import TheActualWittCyclotomicAlgebraIsADiscreteValuationRing433
public import WittSpectralCoefficients433
public import NewProof.FramedTeich

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The actual spectral ball has the shifted root as uniformizer

The translated cyclotomic equation gives the DVR and maximal ideal.
The unit-ball topology is retained throughout.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing LiftingAudit LiftingCharZero.PadicFixedDeterminant

variable {p s : ℕ} [Fact p.Prime] {L E : Type} [Field L] [Finite L] [CharP L p]
    [Field E] {ζ : E}

theorem shifted_dvr [Algebra (WittVector p L) E] (O : Subring E)
    (hO : O = (Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)).toSubring)
    (π : O) (hπ : (π:E) = ζ - 1) (hz : IsPrimitiveRoot ζ (p^(s+1))) :
    ∃ dvr : IsDiscreteValuationRing O, letI := dvr;
      maximalIdeal O = Ideal.span ({π} : Set O) := by
  subst O
  obtain ⟨dvr,he,_⟩ :=
    theActualWittCyclotomicAlgebraIsADiscreteValuationRing433 p L E ζ s hz
  let A := shiftedCyclotomicCoefficientAlgebra433 (WittVector p L) E ζ
  have ht : (π : A) = shiftedCyclotomicCoordinate433 (WittVector p L) E ζ := Subtype.ext hπ
  exact ⟨dvr,ht.symm ▸ he⟩

variable [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]

local notation "K" => WittFiniteSpectralCarrier433 p L E
local notation "O" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L E)
local notation "W" => WittVector p L

theorem spectral_order (hO : letI : Algebra W E := wittAlgebraOfExtension p L E;
      O = (Algebra.adjoin W ({ζ - 1} : Set E)).toSubring)
    (π : O) (hπ : (π:K) = (ζ - 1 : E)) (hz : IsPrimitiveRoot ζ (p^(s+1))) :
    IsDiscreteValuationRing O ∧ maximalIdeal O = Ideal.span ({π} : Set O) ∧
    Irreducible π ∧ IsAdic (maximalIdeal O) ∧ IsAdicComplete (maximalIdeal O) O := by
  let : Algebra W E := wittAlgebraOfExtension p L E
  obtain ⟨dvr,hm⟩ := shifted_dvr (L := L) (E := E) (ζ := ζ) O hO π hπ hz
  let : IsDiscreteValuationRing O := dvr
  have hpos : π ≠ 0 := by
    intro he
    exact hz.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero s) (Fact.out : p.Prime).one_lt)
      (sub_eq_zero.mp (hπ.symm.trans (congrArg (fun x : O => (x:K)) he)))
  have hi : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm
  exact ⟨dvr,hm,hi,spectralUnitBall_isAdic_of_maximalIdeal_span433 π hpos hm,
    spectralUnitBall_isAdicComplete_of_maximalIdeal_span433 π hpos hm⟩

#print axioms spectral_order
end NewProof.Framed
