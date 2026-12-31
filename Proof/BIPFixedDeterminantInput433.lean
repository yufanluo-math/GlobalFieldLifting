module

public import ActualFlatPowerSeriesPresentation433
public import FixedDeterminantCoefficientBaseChange433
public import ContinuousFixedDeterminantQuotient433
public import RegularPresentationDimension433
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing RingTheory.Sequence

universe u

variable {W k B G n σ : Type u}
variable [CommRing W] [IsLocalRing W] [TopologicalSpace W] [IsTopologicalRing W]
variable [Field k]
variable [CommRing B] [IsLocalRing B] [Algebra W B] [TopologicalSpace B]
variable [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] [Fintype σ]

/-- Precise coefficient-ring input from framed representability,
fixed-determinant base change, and the special-fibre conclusions of BIP.
For the manuscript the base is the actual Witt ring and the uniformizer
is its rational prime. The determinant and residual frame are literal. -/
structure BIPFixedDeterminantInput433
    (resW : W →+* k) (π : W) (barρ : G →* GL n k) (ψ : G →* Wˣ)
    (relationCount localDegree : ℕ) where
  noetherian : IsNoetherianRing B
  complete : IsAdicComplete (maximalIdeal B) B
  topology : IsAdic (maximalIdeal B)
  coefficientLocal : IsLocalHom (algebraMap W B)
  flat : Module.Flat W B
  residue : B →+* k
  residueKernel : RingHom.ker residue = maximalIdeal B
  residueSurjective : Function.Surjective residue
  universal : G →* GL n B
  universalContinuous : Continuous universal
  universalDeterminant :
    GeneralLinearGroup.det.comp universal = (Units.map (algebraMap W B)).comp ψ
  universalReduction : (GeneralLinearGroup.map residue).comp universal = barρ
  representsArtin :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra W A]
      [TopologicalSpace A] [DiscreteTopology A] (red : A →+* k),
      RingHom.ker red = maximalIdeal A → Function.Surjective red →
      red.comp (algebraMap W A) = resW →
      ∀ (ρ : G →* GL n A), Continuous ρ →
        GeneralLinearGroup.det.comp ρ = (Units.map (algebraMap W A)).comp ψ →
        (GeneralLinearGroup.map red).comp ρ = barρ →
        ∃! f : B →ₐ[W] A, Continuous f ∧ red.comp f.toRingHom = residue ∧
          (GeneralLinearGroup.map f.toRingHom).comp universal = ρ
  evaluate : MvPowerSeries σ W →ₐ[W] B
  evaluateQuotient : Topology.IsQuotientMap evaluate
  residueOfEvaluation : residue.comp evaluate.toRingHom =
    resW.comp (MvPowerSeries.constantCoeff (σ := σ) (R := W))
  specialDomain : IsDomain (B ⧸ Ideal.span ({algebraMap W B π} : Set B))
  specialNormal : IsIntegrallyClosed (B ⧸ Ideal.span ({algebraMap W B π} : Set B))
  evaluateSpecial : MvPowerSeries σ k →+* (B ⧸ Ideal.span ({algebraMap W B π} : Set B))
  evaluateSpecialSurjective : Function.Surjective evaluateSpecial
  evaluationReduction :
    (Ideal.Quotient.mk (Ideal.span ({algebraMap W B π} : Set B))).comp evaluate.toRingHom =
      evaluateSpecial.comp (MvPowerSeries.map resW)
  specialRelations : Fin relationCount → MvPowerSeries σ k
  specialRelationsGenerate : RingHom.ker evaluateSpecial = Ideal.span (Set.range specialRelations)
  specialRelationsRegular : IsRegular (MvPowerSeries σ k) (List.ofFn specialRelations)
  dimension : Fintype.card σ - relationCount = (Fintype.card n ^ 2 - 1) * (localDegree + 1)

variable {resW : W →+* k} {π : W} {barρ : G →* GL n k} {ψ : G →* Wˣ}
  {r d : ℕ}
variable (M : BIPFixedDeterminantInput433 (B := B) (σ := σ) resW π barρ ψ r d)

/-- Lift the BIP special-fibre relations to the actual complete local
representing ring, preserving the chosen evaluation and topologies. -/
theorem bip_exists_lifted_presentation433 [IsNoetherianRing W]
    [IsAdicComplete (Ideal.span ({π} : Set W)) W]
    (hsurj : Function.Surjective resW) (hπm : π ∈ maximalIdeal W)
    (hπreg : π ∈ nonZeroDivisors W) (hker : RingHom.ker resW = Ideal.span {π}) :
    ∃ (F : Fin r → MvPowerSeries σ W)
      (e : (MvPowerSeries σ W ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B),
      (∀ j, MvPowerSeries.map resW (F j) = M.specialRelations j) ∧
      (∀ x, e (Ideal.Quotient.mk _ x) = M.evaluate x) ∧
      Continuous e ∧ Continuous e.symm := by
  let : IsLocalHom (algebraMap W B) := M.coefficientLocal
  let : Module.Flat W B := M.flat
  let : IsHausdorff (maximalIdeal B) B := M.complete.toIsHausdorff
  obtain ⟨F, e, hF, he⟩ :=
    lift_actual_flat_powerSeries_presentation resW hsurj π hπm hπreg hker M.evaluate
      M.evaluateSpecial M.evaluateSpecialSurjective M.evaluationReduction M.specialRelations
      M.specialRelationsGenerate
  let J := Ideal.span (Set.range F)
  let q := Ideal.Quotient.mk J
  have hq := (QuotientRing.isOpenQuotientMap_mk J).isQuotientMap
  refine ⟨F, e, hF, he, hq.continuous_iff.mpr ?_, M.evaluateQuotient.continuous_iff.mpr ?_⟩
  · have he' : (e : (MvPowerSeries σ W ⧸ J) → B) ∘ q = M.evaluate :=
      funext he
    rw [he']
    exact M.evaluateQuotient.continuous
  · have he' : (e.symm : B → (MvPowerSeries σ W ⧸ J)) ∘ M.evaluate = q := by
      funext x
      change e.symm (M.evaluate x) = q x
      rw [← he x, AlgEquiv.symm_apply_apply]
    rw [he']
    exact hq.continuous

#print axioms bip_exists_lifted_presentation433

end LiftingCharZero.PadicFixedDeterminant
