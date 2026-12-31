module

public import FormalFrobeniusBlocks433
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section


open scoped BigOperators

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

private instance formalFrobeniusExpChar433 {k σ : Type*} [Field k]
    {p : ℕ} [ExpChar k p] : ExpChar (MvPowerSeries σ k) p :=
  expChar_of_injective_ringHom
    (MvPowerSeries.C_injective : Function.Injective
      (MvPowerSeries.C : k →+* MvPowerSeries σ k)) p

/-- The target copy of a ring with scalar map its absolute Frobenius.
The distinct type allows both scalar actions in a single statement. -/
def FrobeniusTarget433 (R : Type*) (_p : ℕ) : Type _ := ULift.{0} R

instance {R : Type*} [CommRing R] {p : ℕ} : CommRing (FrobeniusTarget433 R p) :=
  inferInstanceAs (CommRing (ULift.{0} R))

def frobeniusTargetEquiv433 (R : Type*) [CommRing R] (p : ℕ) :
    FrobeniusTarget433 R p ≃+* R := ULift.ringEquiv

instance {R : Type*} [CommRing R] {p : ℕ} [ExpChar R p] :
    Algebra R (FrobeniusTarget433 R p) :=
  ((frobeniusTargetEquiv433 R p).symm.toRingHom.comp (frobenius R p)).toAlgebra

@[simp] theorem frobeniusTargetEquiv433_algebraMap {R : Type*} [CommRing R]
    {p : ℕ} [ExpChar R p] (r : R) :
    frobeniusTargetEquiv433 R p (algebraMap R (FrobeniusTarget433 R p) r) = r ^ p := rfl

private def formalFrobeniusCombination433 {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {p : ℕ} [ExpChar k p] :
    ((σ → Fin p) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
      FrobeniusTarget433 (MvPowerSeries σ k) p where
  toFun F := (frobeniusTargetEquiv433 (MvPowerSeries σ k) p).symm
    (∑ a, monomial (frobeniusResidueExponent433 a) (1 : k) * F a ^ p)
  map_add' F G := by
    classical
    apply (frobeniusTargetEquiv433 (MvPowerSeries σ k) p).injective
    simp only [map_add, RingEquiv.apply_symm_apply, Pi.add_apply, ← frobenius_def,
      mul_add, Finset.sum_add_distrib]
  map_smul' r F := by
    classical
    apply (frobeniusTargetEquiv433 (MvPowerSeries σ k) p).injective
    simp only [Pi.smul_apply, smul_eq_mul, RingEquiv.apply_symm_apply,
      Algebra.smul_def, map_mul, frobeniusTargetEquiv433_algebraMap,
      mul_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl

/-- The output of the actual formal-series Frobenius is free over its input.
The basis is indexed by the possible exponent remainders. -/
def formalFrobeniusBasis433 {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    {p : ℕ} [ExpChar k p] [PerfectRing k p] (hp : p ≠ 0) :
    Module.Basis (σ → Fin p) (MvPowerSeries σ k) (FrobeniusTarget433 (MvPowerSeries σ k) p) := by
  classical
  let e := frobeniusTargetEquiv433 (MvPowerSeries σ k) p
  let F : ((σ → Fin p) → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k]
      FrobeniusTarget433 (MvPowerSeries σ k) p := formalFrobeniusCombination433
  have hF (c : (σ → Fin p) → MvPowerSeries σ k) :
      e (F c) = ∑ a, monomial (frobeniusResidueExponent433 a) (1 : k) * c a ^ p :=
    e.apply_symm_apply _
  have hinj : Function.Injective F := by
    intro c d h
    apply formalFrobeniusBlock_sum_injective433 hp
    simpa only [hF] using congrArg e h
  have hsurj : Function.Surjective F := by
    intro f
    refine ⟨formalFrobeniusBlock433 (e f), e.injective ?_⟩
    rw [hF, formalFrobeniusBlock_sum433 hp]
  exact (Pi.basisFun (MvPowerSeries σ k) (σ → Fin p)).map
    (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩)

#print axioms frobeniusTargetEquiv433_algebraMap
#print axioms formalFrobeniusBasis433

end LiftingCharZero.PadicFixedDeterminant
