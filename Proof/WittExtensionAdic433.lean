module

public import WittSpectralCoefficients433
public import WittCyclotomicField433
public import SpectralUnitBallAdic433
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

@[expose] public section


noncomputable section

open LiftingCharZero.PadicFixedDeterminant

namespace LiftingAudit

universe u w

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [Finite k] [CharP k p]
variable (E : Type w) [Field E] [CharZero E] [Algebra (wittBaseField p k) E]
  [Module.Finite (wittBaseField p k) E]

local notation "W" => WittVector p k
local notation "K" => wittBaseField p k

local notation "Eᵥ" => WittFiniteSpectralCarrier433 p k E
local notation "B" => ultrametricIntegralRing433 Eᵥ

/-- The maximal ideal of the actual Witt coefficient closure is adically
complete. This is the same maximal ideal that gives its actual residue field. -/
theorem wittFiniteExtension_isAdicComplete433 :
    letI : Algebra W E := wittAlgebraOfExtension p k E
    letI : IsLocalRing ↥(integralClosure W E) :=
      (wittFiniteExtension_integerEquiv433 p k E).symm.isLocalRing
    IsAdicComplete (IsLocalRing.maximalIdeal ↥(integralClosure W E))
      ↥(integralClosure W E) := by
  let : Algebra W E := wittAlgebraOfExtension p k E
  let O := ↥(integralClosure W E)
  let e : O ≃+* B := wittFiniteExtension_integerEquiv433 p k E
  let : IsLocalRing O := e.symm.isLocalRing
  change IsAdicComplete (IsLocalRing.maximalIdeal O) O
  let : IsScalarTower W K E := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero K := wittFraction_charZero433 p k
  let : IsDedekindDomain O := integralClosure.isDedekindDomain W K E
  have hpI : (IsLocalRing.maximalIdeal O).IsPrincipal :=
    maximalIdeal_isPrincipal_of_isDedekindDomain O
  obtain ⟨a, ha⟩ := hpI
  have hm : IsLocalRing.maximalIdeal B = Ideal.span ({e a} : Set B) := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, ha, Ideal.map_span, Set.image_singleton]
  have hπ0 : e a ≠ 0 := by
    intro h
    have hzero : IsLocalRing.maximalIdeal B = ⊥ := by
      simpa only [h, Ideal.span_singleton_zero] using hm
    have hp : (p : B) ∈ IsLocalRing.maximalIdeal B :=
      (mem_integral_maximalIdeal_iff_norm_lt_one (p : B)).mpr
        (wittFiniteExtension_norm_prime_lt_one433 p k E)
    rw [hzero] at hp
    have hpE : (p : Eᵥ) = 0 := congrArg (fun x : B => (x : Eᵥ)) (Ideal.mem_bot.mp hp)
    exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hpE
  have hB := spectralUnitBall_isAdicComplete_of_maximalIdeal_span433 (e a) hπ0 hm
  apply (IsAdicComplete.congr_ringEquiv (IsLocalRing.maximalIdeal O) e).mp
  simpa only [IsLocalRing.map_ringEquiv_maximalIdeal] using hB

#print axioms wittFiniteExtension_isAdicComplete433

end LiftingAudit
