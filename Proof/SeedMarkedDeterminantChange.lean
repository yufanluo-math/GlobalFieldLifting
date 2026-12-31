module

public import SeedMarkedFrobeniusChange

@[expose] public section


/-! The signed vector determinant is unchanged upon replacing both
local marks by any other marks with the specified character values. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1250000
set_option quotPrecheck false
set_option hygiene false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} [NeZero n]

local notation "S" => zmodRep.{0} G n

theorem seedMarkedDeterminant_change_marks
    {A B : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B]
    [Finite (cohomology A 1)] [Finite (cohomology B 1)]
    (hn : n ≠ 1) (hA : ∀ g (a : A), A.ρ g a = a) (hnA : ∀ a : A, n • a = 0)
    (hB : ∀ g (b : B), B.ρ g b = b) (hnB : ∀ b : B, n • b = 0)
    (hcA : Nat.card (cohomology A 1) = Nat.card A * Nat.card A)
    (hcB : Nat.card (cohomology B 1) = Nat.card B * Nat.card B)
    (β : A →+ B →+ ZMod n)
    (φ φ' τ τ' : G) (u t : cocycles (S) 1)
    (huφ : zmodCocycleHom u φ = 1) (huφ' : zmodCocycleHom u φ' = 1)
    (huτ : zmodCocycleHom u τ = 0) (huτ' : zmodCocycleHom u τ' = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1) (htτ' : zmodCocycleHom t τ' = 1)
    (x : cocycles A 1) (y : cocycles B 1) :
    β (degreeOneCocycleValue A x φ') (degreeOneCocycleValue B y τ') -
        β (degreeOneCocycleValue A x τ') (degreeOneCocycleValue B y φ') =
      β (degreeOneCocycleValue A x φ) (degreeOneCocycleValue B y τ) -
        β (degreeOneCocycleValue A x τ) (degreeOneCocycleValue B y φ) := by
  rw [seedTrivialCoefficient_change_tame_mark A hn hA hnA hcA φ τ τ' u t x huφ huτ huτ' htφ htτ htτ',
    seedTrivialCoefficient_change_tame_mark B hn hB hnB hcB φ τ τ' u t y huφ huτ huτ' htφ htτ htτ',
    seedTrivialCoefficient_change_frobenius A hn hA hnA hcA φ φ' τ u t x huφ huφ' huτ htφ htτ,
    seedTrivialCoefficient_change_frobenius B hn hB hnB hcB φ φ' τ u t y huφ huφ' huτ htφ htτ]
  exact seedMarkedDeterminant_add_common_multiple β _ _ _ _ _

#print axioms seedMarkedDeterminant_change_marks

end LiftingAudit
