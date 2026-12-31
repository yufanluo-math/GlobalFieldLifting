module

public import NewProof.TowerEmbedding
public import PadicWittCocycleCoefficients

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The analytic ring is the actual integral closure of the p-adic
integers, with its unaltered spectral topology. -/
noncomputable section
namespace NewProof.Tower
open IsLocalRing LiftingCharZero.PadicFixedDeterminant LiftingAudit NewProof.Framed
open scoped Padic
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000

variable {p s d h : ℕ} [Fact p.Prime] {L A : Type} [Field L] [Finite L] [CharP L p]
    [Field A] [Algebra (wittBaseField p L) A] {z z₀ : A}
local notation "W" => WittVector p L
local notation "Q" => wittBaseField p L
local notation "O[" D "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)
local notation "inc[" D "]" => wittFiniteExtension_integerMap433 p L D
variable {E D : Type} [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]

local notation "F" => WittFiniteSpectralCarrier433 p L E
open LiftingAudit.WittFractionPadicBase

@[instance_reducible]
def spectralPadic (p : ℕ) [Fact p.Prime] (L E : Type) [Field L] [Finite L] [CharP L p]
    [Field E] [Algebra (wittBaseField p L) E] :
    Algebra ℤ_[p] (WittFiniteSpectralCarrier433 p L E) :=
  letI := extensionPadicAlgebra p L (WittFiniteSpectralCarrier433 p L E)
  ((algebraMap ℚ_[p] (WittFiniteSpectralCarrier433 p L E)).comp
    (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance : Algebra ℚ_[p] F := extensionPadicAlgebra p L F
local instance : Algebra ℤ_[p] F := spectralPadic p L E
local instance : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq' rfl

theorem ball_eq :
    O[E] = (integralClosure ℤ_[p] F).toSubring := by
  let : Algebra W F := wittAlgebraOfExtension p L F
  let : Algebra ℤ_[p] W := (zToWitt p L).toAlgebra
  let : Module.Finite ℤ_[p] W := finite_over_integers p L
  let : IsScalarTower ℤ_[p] W F := IsScalarTower.of_algebraMap_eq fun x =>
    congrArg (algebraMap Q F) (rationalPadicMap_on_integers p L x)
  let e := wittFiniteExtension_integerEquiv433 p L E
  ext x
  change x ∈ O[E] ↔ IsIntegral ℤ_[p] x
  have hi : IsIntegral ℤ_[p] x ↔ IsIntegral W x := ⟨IsIntegral.tower_top,isIntegral_trans x⟩
  rw [hi]
  exact ⟨fun h => (e.symm ⟨x,h⟩).property,fun h => (e ⟨x,h⟩).property⟩

theorem ball_fraction : IsFractionRing O[E] F := by
  let : Module.Finite ℚ_[p] F := extension_finiteDimensional p L F
  rw [ball_eq]
  exact integralClosure.isFractionRing_of_finite_extension ℚ_[p] F

theorem ball_scalars :
    ∃ _ : Algebra ℤ_[p] O[E], Module.Finite ℤ_[p] O[E] ∧
      Function.Injective (algebraMap ℤ_[p] O[E]) ∧ IsScalarTower ℤ_[p] O[E] F := by
  let : Module.Finite ℚ_[p] F := extension_finiteDimensional p L F
  rw [ball_eq]
  obtain ⟨_,fin,inj⟩ := LiftingAudit.NumberField.actualFinitePadicFieldIntegralClosureIsFiniteDVR433 p F
  let : Algebra ℤ_[p] ↥(integralClosure ℤ_[p] F).toSubring :=
    inferInstanceAs (Algebra ℤ_[p] ↥(integralClosure ℤ_[p] F))
  exact ⟨this,fin,inj,
    IsScalarTower.of_algebraMap_eq' rfl⟩

theorem scalar_continuous {R : Type} [CommRing R] [IsLocalRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (hi : Function.Injective (algebraMap ℤ_[p] R)) (ad : IsAdic (maximalIdeal R)) :
    Continuous (algebraMap ℤ_[p] R) := by
  have h : (algebraMap ℤ_[p] R).IsIntegral := fun x => IsIntegral.of_finite _ x
  let : IsLocalHom (algebraMap ℤ_[p] R) := h.isLocalHom hi
  apply local_continuous _ _ ad
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact padicInt_isAdic_prime p

#print axioms ball_fraction
#print axioms ball_scalars
#print axioms scalar_continuous
end NewProof.Tower
end
