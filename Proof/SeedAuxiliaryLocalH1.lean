module

public import LocalDegreeOneSquareCardinality

@[expose] public section


/-! At a place where the coefficient exponent is a unit, the order of
the finite coefficient is a unit. This provides both the finiteness and
the exact cardinality used in the marked local coordinates. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1250000

theorem seed_annihilator_card_isUnit {R U : Type} [CommRing R] [AddCommGroup U] [Finite U]
    (n : ℕ) (hunit : IsUnit (n : R)) (hU : ∀ u : U, n • u = 0) :
    IsUnit (Nat.card U : R) := by
  have hdiv : (Nat.card U : R) ∣ (n : R) ^ AddGroup.rank U := by
    simpa only [Nat.coe_castRingHom, map_pow] using
      map_dvd (Nat.castRingHom R) (card_dvd_exponent_nsmul_rank' U hU)
  exact isUnit_of_dvd_unit hdiv (hunit.pow _)

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]

theorem seedAuxiliaryLocalH1_finite_and_card (A : Rep (ULift.{0} ℤ) Gal(Ω/F))
    [IsDiscreteRep A] [Finite A] {n : ℕ} (hunit : IsUnit (n : 𝒪[F]))
    (hAnn : ∀ a : A, n • a = 0) (hA : ∀ g a, A.ρ g a = a) (hnorm : n ∣ Nat.card 𝓀[F] - 1) :
    Finite (cohomology A 1) ∧ Nat.card (cohomology A 1) = Nat.card A * Nat.card A := by
  have hnF : (n : F) ≠ 0 := by
    simpa only [map_natCast] using (hunit.map (𝒪[F]).subtype).ne_zero
  have haU : IsUnit (Nat.card A : 𝒪[F]) := seed_annihilator_card_isUnit n hunit hAnn
  have haF : (Nat.card A : F) ≠ 0 := by
    simpa only [map_natCast] using (haU.map (𝒪[F]).subtype).ne_zero
  exact ⟨finite_cohomology_localField A haF 1, localDegreeOne_card_square_of_unitOrder A hnF hAnn haU hA hnorm⟩

#print axioms seedAuxiliaryLocalH1_finite_and_card

end LiftingAudit
