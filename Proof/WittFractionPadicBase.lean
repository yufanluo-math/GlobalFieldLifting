module

public import FiniteWittFractionExtension
public import Mathlib.RingTheory.WittVector.Compare

@[expose] public section


noncomputable section

namespace LiftingAudit.WittFractionPadicBase

variable (p : ℕ) [Fact p.Prime]

local notation "W0" => WittVector p (ZMod p)
local notation "F0" => FractionRing W0

/-- The actual equivalence of fraction fields extends the Witt
    comparison on the actual p-adic integers. -/
def primeResidueFractionEquiv : ℚ_[p] ≃+* F0 :=
  IsFractionRing.ringEquivOfRingEquiv (WittVector.equiv p).symm

theorem primeResidueFractionEquiv_on_integers (t : ℤ_[p]) :
    primeResidueFractionEquiv p (algebraMap ℤ_[p] ℚ_[p] t) =
      algebraMap W0 F0 ((WittVector.equiv p).symm t) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ t

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "FK" => FractionRing W

def residuePrimeMap : ZMod p →+* k := ZMod.castHom (dvd_refl p) k

def rationalPadicMap : ℚ_[p] →+* FK :=
  (wittFractionMap p (residuePrimeMap p k)).comp (primeResidueFractionEquiv p).toRingHom

omit [PerfectRing k p] in
theorem rationalPadicMap_on_integers (t : ℤ_[p]) :
    rationalPadicMap p k (algebraMap ℤ_[p] ℚ_[p] t) =
      algebraMap W FK (WittVector.map (residuePrimeMap p k) ((WittVector.equiv p).symm t)) := by
  exact (congrArg (wittFractionMap p (residuePrimeMap p k))
    (primeResidueFractionEquiv_on_integers p t)).trans (wittFractionMap_algebraMap p _ _)

@[instance_reducible]
def wittFractionPadicAlgebra : Algebra ℚ_[p] FK := (rationalPadicMap p k).toAlgebra

/-- Over a finite residue field, the actual Witt fraction field is
    finite over the p-adic rationals through the actual comparison map. -/
theorem wittFraction_finiteDimensional [Finite k] :
    letI := wittFractionPadicAlgebra p k
    FiniteDimensional ℚ_[p] FK := by
  let : Algebra ℚ_[p] F0 := (primeResidueFractionEquiv p).toRingHom.toAlgebra
  let : Algebra F0 FK := (wittFractionMap p (residuePrimeMap p k)).toAlgebra
  let : Algebra ℚ_[p] FK := wittFractionPadicAlgebra p k
  let : IsScalarTower ℚ_[p] F0 FK := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite ℚ_[p] F0 :=
    Module.Finite.of_surjective (Algebra.ofId ℚ_[p] F0).toLinearMap
      (primeResidueFractionEquiv p).surjective
  let : Module.Finite F0 FK := finiteWittFractionExtension p (residuePrimeMap p k)
  exact Module.Finite.trans F0 FK

variable (E : Type*) [Field E] [Algebra (FractionRing (WittVector p k)) E]
  [FiniteDimensional (FractionRing (WittVector p k)) E]

@[instance_reducible]
def extensionPadicAlgebra : Algebra ℚ_[p] E :=
  ((algebraMap FK E).comp (rationalPadicMap p k)).toAlgebra

theorem extension_finiteDimensional [Finite k] :
    letI := extensionPadicAlgebra p k E
    FiniteDimensional ℚ_[p] E := by
  let := wittFractionPadicAlgebra p k
  let := extensionPadicAlgebra p k E
  let : IsScalarTower ℚ_[p] FK E := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite ℚ_[p] FK := wittFraction_finiteDimensional p k
  exact Module.Finite.trans FK E

#print axioms primeResidueFractionEquiv_on_integers
#print axioms rationalPadicMap_on_integers
#print axioms wittFraction_finiteDimensional
#print axioms extension_finiteDimensional

end LiftingAudit.WittFractionPadicBase
