module

public import WittLiftStatement
public import WittCoefficientSection433
public import UltrametricIntegralLocalRing
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


noncomputable section

namespace LiftingAudit

universe u w

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "K" => wittBaseField p k

/-- Once the actual integral closure is local, its actual residue field
has the required Witt residue embedding. No independently chosen residue
field identification is needed. -/
theorem compatibleWittLiftCoefficients_of_local_integralClosure433
    (E : Type w) [Field E] [CharZero E] [Algebra K E] [Module.Finite K E]
    [IsLocalRing (wittCoefficientIntegers p k E)] :
    ∃ C : WittLiftCoefficients.{u,w} p k, C.field = E ∧ C.compatibleResidue p k := by
  let : Algebra W E := wittAlgebraOfExtension p k E
  let : IsLocalRing ↥(integralClosure W E) :=
    ‹IsLocalRing (wittCoefficientIntegers p k E)›
  let O := wittCoefficientIntegers p k E
  let f : W →+* O := by
    change W →+* ↥(integralClosure W E)
    exact algebraMap W _
  let I : Ideal O := IsLocalRing.maximalIdeal O
  have hmax : (I.comap f).IsMaximal := by
    change ((IsLocalRing.maximalIdeal ↥(integralClosure W E)).comap
      (algebraMap W ↥(integralClosure W E))).IsMaximal
    apply Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
  have hI : I.comap f = IsLocalRing.maximalIdeal W := IsLocalRing.eq_maximalIdeal hmax
  have hp : (p : O) ∈ I := by
    rw [← map_natCast f]
    change (p : W) ∈ I.comap f
    rw [hI, IsLocalRing.mem_maximalIdeal]
    exact (WittVector.irreducible p).not_isUnit
  obtain ⟨sec, hsec⟩ := LiftingCharZero.PadicFixedDeterminant.actual_witt_coefficient_section433 f I hp
  let C : WittLiftCoefficients.{u,w} p k := {
    field := E
    fieldStructure := inferInstance
    characteristicZero := inferInstance
    baseAlgebra := inferInstance
    finiteExtension := inferInstance
    localIntegers := inferInstance
    residueEmbedding := sec
  }
  exact ⟨C, rfl, hsec⟩

/-- A ring equivalence from the actual integral closure to the actual
spectral unit-ball ring is sufficient to install the coefficient object
and its compatible residue embedding. -/
theorem compatibleWittLiftCoefficients_of_norm_ring_equiv433
    (E : Type w) [NormedField E] [IsUltrametricDist E] [CharZero E]
    [Algebra K E] [Module.Finite K E]
    (e : wittCoefficientIntegers p k E ≃+*
      LiftingCharZero.PadicFixedDeterminant.ultrametricIntegralRing433 E) :
    ∃ C : WittLiftCoefficients.{u,w} p k, C.field = E ∧ C.compatibleResidue p k := by
  let : IsLocalRing (wittCoefficientIntegers p k E) := e.symm.isLocalRing
  exact compatibleWittLiftCoefficients_of_local_integralClosure433 E

#print axioms compatibleWittLiftCoefficients_of_local_integralClosure433
#print axioms compatibleWittLiftCoefficients_of_norm_ring_equiv433

end LiftingAudit
