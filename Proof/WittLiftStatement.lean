module

public import FixedSupportLiftAssembly
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

@[expose] public section


/-! The characteristic-zero coefficient and ramification requirements
of the manuscript, with the original Witt-vector base field. -/

noncomputable section

namespace LiftingAudit

open Matrix IsDedekindDomain FunctionFieldRestrictedLocalization

universe u w v

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]

abbrev wittBaseField := FractionRing (WittVector p k)

@[instance_reducible]
def wittAlgebraOfExtension (E : Type w) [Field E] [Algebra (wittBaseField p k) E] :
    Algebra (WittVector p k) E :=
  ((algebraMap (wittBaseField p k) E).comp (algebraMap (WittVector p k) (wittBaseField p k))).toAlgebra

def wittCoefficientIntegers (E : Type w) [Field E] [Algebra (wittBaseField p k) E] : Type w :=
  letI := wittAlgebraOfExtension p k E
  ↥(integralClosure (WittVector p k) E)

instance (E : Type w) [Field E] [Algebra (wittBaseField p k) E] :
    CommRing (wittCoefficientIntegers p k E) := by
  unfold wittCoefficientIntegers
  infer_instance

/-- The coefficient ring is the integral closure in a finite extension
of the fraction field of the specified Witt vectors. -/
structure WittLiftCoefficients where
  field : Type w
  [fieldStructure : Field field]
  [characteristicZero : CharZero field]
  [baseAlgebra : Algebra (wittBaseField p k) field]
  [finiteExtension : Module.Finite (wittBaseField p k) field]
  [localIntegers : IsLocalRing (wittCoefficientIntegers p k field)]
  residueEmbedding : k →+* @IsLocalRing.ResidueField (wittCoefficientIntegers p k field) _ localIntegers

namespace WittLiftCoefficients

attribute [instance] fieldStructure characteristicZero baseAlgebra finiteExtension localIntegers

variable (C : WittLiftCoefficients.{u, w} p k)

abbrev integers := wittCoefficientIntegers p k C.field

def wittInclusion : WittVector p k →+* C.integers p k := by
  change WittVector p k →+* wittCoefficientIntegers p k C.field
  unfold wittCoefficientIntegers
  exact algebraMap _ _

def compatibleResidue : Prop :=
  (IsLocalRing.residue (C.integers p k)).comp (C.wittInclusion p k) =
    C.residueEmbedding.comp (WittVector.constantCoeff (p := p))

end WittLiftCoefficients

variable (A K : Type u) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The desired conclusion, in a given Dedekind model of the global field.
The full function-field model includes the finite set of missing places
among the allowed places. -/
def admitsWittLift (barρ : Absolute K →* GL ι k) : Prop :=
  ∃ C : WittLiftCoefficients.{u, u} p k, C.compatibleResidue p k ∧
    let : TopologicalSpace (C.integers p k) :=
      (IsLocalRing.maximalIdeal (C.integers p k)).adicTopology
    ∃ ρ : Absolute K →* GL ι (C.integers p k),
      isFinitelyRamifiedLift A K (IsLocalRing.residue _) C.residueEmbedding barρ ρ

#print axioms admitsWittLift

end LiftingAudit
