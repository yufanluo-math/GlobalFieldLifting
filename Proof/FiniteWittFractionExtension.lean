module

public import FiniteWittResidueExtension
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section


/-! A finite residue-field enlargement induces a finite extension of
the two actual Witt fraction fields. -/

noncomputable section

namespace LiftingAudit

open scoped nonZeroDivisors

variable (p : ℕ) [Fact p.Prime] {k l : Type*} [Field k] [Field l] [CharP k p] [CharP l p]
  [PerfectRing k p] [PerfectRing l p] (j : k →+* l)

local notation "W" => WittVector p k
local notation "W'" => WittVector p l
local notation "E" => FractionRing W
local notation "E'" => FractionRing W'

def wittFractionMap : E →+* E' :=
  IsFractionRing.map (WittVector.map_injective (p := p) j j.injective)

omit [CharP k p] [PerfectRing k p] [PerfectRing l p] in
theorem wittFractionMap_algebraMap (x : W) :
    wittFractionMap p j (algebraMap W E x) =
      algebraMap W' E' (WittVector.map j x) := by
  unfold wittFractionMap IsFractionRing.map
  exact IsLocalization.map_eq _ x

private theorem tower_of_algebra_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C]
    (h : ∀ x : A, algebraMap A C x = algebraMap B C (algebraMap A B x)) :
    @IsScalarTower A B C Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq h

theorem finiteWittFractionExtension [Finite l] :
    let : Algebra E E' := (wittFractionMap p j).toAlgebra
    Module.Finite E E' := by
  let : Algebra W W' := (WittVector.map j).toAlgebra
  let : Algebra E E' := (wittFractionMap p j).toAlgebra
  let : Algebra W E' := ((algebraMap W' E').comp (algebraMap W W')).toAlgebra
  have : @IsScalarTower W W' E' Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    tower_of_algebra_map (fun _ => rfl)
  have : @IsScalarTower W E E' Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    tower_of_algebra_map (fun x => (wittFractionMap_algebraMap p j x).symm)
  let : Module.Finite W W' := finiteWittResidueExtension p j
  let : IsIntegralClosure W' W E' := IsIntegralClosure.of_isIntegrallyClosed W' W E'
  let : Algebra.IsAlgebraic E E' := isAlgebraic_of_isFractionRing W W' E E'
  let : IsLocalization (Algebra.algebraMapSubmonoid W' W⁰) E' :=
    IsIntegralClosure.isLocalization W E E' W'
  exact Module.Finite.of_isLocalization W W' W⁰

#print axioms wittFractionMap_algebraMap
#print axioms finiteWittFractionExtension

end LiftingAudit
