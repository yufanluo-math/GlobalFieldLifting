module

public import SeedTrivialCoefficientDecomposition

@[expose] public section


/-! Changing to another arithmetic Frobenius lift adds the same
multiple of the inertia evaluation in both scalar or vector slots. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1450000
set_option quotPrecheck false
set_option hygiene false

theorem seedMarkedDeterminant_add_common_multiple {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (β : A →+ B →+ C) (m : ℕ) (x i : A) (y j : B) :
    β (x + m • i) j - β i (y + m • j) = β x j - β i y := by
  simp only [map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply]
  abel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} [NeZero n]

local notation "S" => zmodRep.{0} G n

theorem seedTrivialCoefficient_at_any_element
    (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite (cohomology A 1)]
    (hn : n ≠ 1) (hA : ∀ g (a : A), A.ρ g a = a) (hAnn : ∀ a : A, n • a = 0)
    (hcard : Nat.card (cohomology A 1) = Nat.card A * Nat.card A)
    (φ τ g : G) (u t : cocycles (S) 1) (z : cocycles A 1)
    (huφ : zmodCocycleHom u φ = 1)
    (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1) :
    degreeOneCocycleValue A z g =
      (zmodCocycleHom u g).val • degreeOneCocycleValue A z φ +
      (zmodCocycleHom t g).val • degreeOneCocycleValue A z τ := by
  have hs := congrArg (trivialDegreeOneEvaluate A hA g)
    (seedTrivialCoefficient_decomposition A hn hA hAnn hcard φ τ u t z huφ huτ htφ htτ)
  dsimp only at hs
  rw [trivialDegreeOneEvaluate_mk, map_add, seedScalarCoefficient_at_mark hA,
    seedScalarCoefficient_at_mark hA] at hs
  exact hs

theorem seedTrivialCoefficient_change_frobenius
    (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite (cohomology A 1)]
    (hn : n ≠ 1) (hA : ∀ g (a : A), A.ρ g a = a) (hAnn : ∀ a : A, n • a = 0)
    (hcard : Nat.card (cohomology A 1) = Nat.card A * Nat.card A)
    (φ φ' τ : G) (u t : cocycles (S) 1) (z : cocycles A 1)
    (huφ : zmodCocycleHom u φ = 1) (huφ' : zmodCocycleHom u φ' = 1)
    (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1) :
    degreeOneCocycleValue A z φ' = degreeOneCocycleValue A z φ +
      (zmodCocycleHom t φ').val • degreeOneCocycleValue A z τ := by
  simpa only [huφ', ZMod.val_one'' hn, one_nsmul] using
    seedTrivialCoefficient_at_any_element A hn hA hAnn hcard φ τ φ' u t z huφ huτ htφ htτ

theorem seedTrivialCoefficient_change_tame_mark
    (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite (cohomology A 1)]
    (hn : n ≠ 1) (hA : ∀ g (a : A), A.ρ g a = a) (hAnn : ∀ a : A, n • a = 0)
    (hcard : Nat.card (cohomology A 1) = Nat.card A * Nat.card A)
    (φ τ τ' : G) (u t : cocycles (S) 1) (z : cocycles A 1)
    (huφ : zmodCocycleHom u φ = 1) (huτ : zmodCocycleHom u τ = 0)
    (huτ' : zmodCocycleHom u τ' = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1)
    (htτ' : zmodCocycleHom t τ' = 1) :
    degreeOneCocycleValue A z τ' = degreeOneCocycleValue A z τ := by
  simpa only [huτ', htτ', ZMod.val_zero, ZMod.val_one'' hn, zero_nsmul, one_nsmul, zero_add] using
    seedTrivialCoefficient_at_any_element A hn hA hAnn hcard φ τ τ' u t z huφ huτ htφ htτ

#print axioms seedMarkedDeterminant_add_common_multiple
#print axioms seedTrivialCoefficient_change_frobenius
#print axioms seedTrivialCoefficient_change_tame_mark

end LiftingAudit
