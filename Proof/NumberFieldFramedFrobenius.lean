module

public import GroundTheory.GlobalFields.TateThesis.Chebotarev
public import GroundTheory.GlobalFields.TateThesis.ChebotarevFrobenius

@[expose] public section


/-! Chebotarev with an exact framed arithmetic Frobenius and a finite
set to avoid, using the upstream number-field density theorem. -/

open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise

namespace LiftingAudit.NumberField

open GroundTheory.Global

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option diagnostics true
set_option maxSynthPendingDepth 3

universe u

noncomputable section

theorem exists_exact_framed_frobenius {K L : Type u}
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧
      (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
        w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
      ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
        arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal = σ := by
  classical
  let C : Set Gal(L/K) := {τ | IsConj σ τ}
  have hC : ∀ ρ ∈ C, ∀ τ : Gal(L/K), τ * ρ * τ⁻¹ ∈ C :=
    fun ρ hρ τ => hρ.trans (isConj_iff.2 ⟨τ, rfl⟩)
  let A : Set (HeightOneSpectrum (𝓞 K)) :=
    {v | (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧ ∃ w : HeightOneSpectrum (𝓞 L),
      w.asIdeal.LiesOver v.asIdeal ∧ arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal ∈ C}
  have hdens : A.HasDirichletDensity (Nat.card C / Nat.card Gal(L/K)) :=
    hasDirichletDensity_setOf_exists_arithFrobAt_mem (K := K) (L := L) C hC
  have : Nonempty C := ⟨⟨σ, IsConj.refl σ⟩⟩
  have hpos : (0 : ℝ) < Nat.card C / Nat.card Gal(L/K) :=
    div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
  have hsome : (A \ S).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have hzero := hasDirichletDensity_zero_of_finite (K := K) (hS.subset hne)
    exact (ne_of_gt hpos) (hdens.dirichletDensity_eq.symm.trans hzero.dirichletDensity_eq)
  obtain ⟨v, ⟨hunram, w, hw, hconj⟩, hvS⟩ := hsome
  obtain ⟨τ, hτ⟩ := isConj_iff.1 (show IsConj σ (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) from hconj).symm
  refine ⟨v, hvS, hunram, τ • w, ?_, ?_⟩
  · apply (AdeleBaseChange.below_eq_iff _ _).mp
    rw [below_smul]
    exact (AdeleBaseChange.below_eq_iff _ _).mpr hw
  · rw [arithFrobAt_smul τ w (hunram w hw)]
    exact hτ

#print axioms exists_exact_framed_frobenius

end

end LiftingAudit.NumberField
