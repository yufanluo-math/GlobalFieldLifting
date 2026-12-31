module

public import WittSpectralCoefficients433
public import WittCyclotomicField433
public import SpectralUnitBallAdic433
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section


noncomputable section

open scoped Topology
open LiftingCharZero.PadicFixedDeterminant

namespace LiftingAudit

/-- The norm topology of the actual spectral closed unit ball of a finite
Witt fraction-field extension is its maximal-ideal-adic topology. -/
theorem wittFiniteExtension_spectral_isAdic433
    (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Finite k] [CharP k p] [Field E]
    [CharZero E] [Algebra (wittBaseField p k) E] [Module.Finite (wittBaseField p k) E] :
    IsAdic (IsLocalRing.maximalIdeal (ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p k E))) := by
  let W := WittVector p k
  let L := wittBaseField p k
  let B := ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p k E)
  let : Algebra W E := wittAlgebraOfExtension p k E
  let : IsScalarTower W L E := IsScalarTower.of_algebraMap_eq' rfl
  let : CharZero L := wittFraction_charZero433 p k
  let O := ↥(integralClosure W E)
  let e : O ≃+* B := wittFiniteExtension_integerEquiv433 p k E
  let : IsLocalRing O := e.symm.isLocalRing
  let : IsDedekindDomain O := integralClosure.isDedekindDomain W L E
  obtain ⟨a, ha⟩ := maximalIdeal_isPrincipal_of_isDedekindDomain O
  have hm : IsLocalRing.maximalIdeal B = Ideal.span ({e a} : Set B) := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, ha, Ideal.map_span, Set.image_singleton]
  have hp : (p : B) ∈ IsLocalRing.maximalIdeal B :=
    (mem_integral_maximalIdeal_iff_norm_lt_one _).mpr
      (wittFiniteExtension_norm_prime_lt_one433 p k E)
  have hπ0 : e a ≠ 0 := by
    intro hz
    rw [hm, hz, Ideal.span_singleton_zero, Ideal.mem_bot] at hp
    have hpE : (p : WittFiniteSpectralCarrier433 p k E) = 0 :=
      congrArg (fun x : B => (x : WittFiniteSpectralCarrier433 p k E)) hp
    exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero hpE
  exact spectralUnitBall_isAdic_of_maximalIdeal_span433 (e a) hπ0 hm

/-- A ring isomorphism of local rings equipped with their maximal-ideal-adic
topologies is continuous. -/
theorem ringEquiv_continuous_of_maximalIdeal_isAdic433 {R S : Type*}
    [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CommRing S] [IsLocalRing S] [TopologicalSpace S] [IsTopologicalRing S]
    (e : R ≃+* S) (hR : IsAdic (IsLocalRing.maximalIdeal R))
    (hS : IsAdic (IsLocalRing.maximalIdeal S)) : Continuous e := by
  apply continuous_of_continuousAt_zero e.toRingHom.toAddMonoidHom
  change Filter.Tendsto e (𝓝 0) (𝓝 (e 0))
  rw [map_zero, hR.hasBasis_nhds_zero.tendsto_iff hS.hasBasis_nhds_zero]
  refine fun n _ => ⟨n, trivial, fun z hz => ?_⟩
  change e z ∈ (IsLocalRing.maximalIdeal S) ^ n
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hz

#print axioms wittFiniteExtension_spectral_isAdic433
#print axioms ringEquiv_continuous_of_maximalIdeal_isAdic433

end LiftingAudit
