module

public import Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.ExistsValuationSubringLiftOfSpecialFibre

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open IsLocalRing

set_option maxHeartbeats 1600000

/-- A nonzero nonunit of a local Noetherian domain survives in a
one-dimensional local domain quotient. -/
theorem exists_one_dimensional_quotient_avoiding {A : Type*} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] (g : A) (hg : g ≠ 0) (hgm : g ∈ maximalIdeal A) :
    ∃ (q : Ideal A) (_ : q.IsPrime), g ∉ q ∧ q < maximalIdeal A ∧ ringKrullDim (A ⧸ q) = 1 := by
  let U := (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum A))
  obtain ⟨x, hxU, hxm, hdim⟩ := GlobalTheory.exists_mem_height_map_le_one
    (maximalIdeal A) (PrimeSpectrum.basicOpen g).isOpen ⟨⟨⊥, Ideal.isPrime_bot⟩, hg, bot_le⟩
  let q := x.asIdeal
  have : q.IsPrime := x.isPrime
  let B := A ⧸ q
  let Q := Ideal.Quotient.mk q
  have hQ : Function.Surjective Q := Ideal.Quotient.mk_surjective
  let : IsLocalRing B := IsLocalRing.of_surjective' Q hQ
  have hnot : g ∉ q := hxU
  have hqm : q < maximalIdeal A := lt_of_le_of_ne hxm (fun he => hnot (he ▸ hgm))
  have hmap : (maximalIdeal A).map Q = maximalIdeal B := map_maximalIdeal_of_surjective Q hQ
  have hgB : Q g ≠ 0 := fun he => hnot (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have hmB : maximalIdeal B ≠ ⊥ := by
    have h : Q g ∈ maximalIdeal B := hmap ▸ Ideal.mem_map_of_mem Q hgm
    intro he
    exact hgB ((Submodule.mem_bot B).mp (he ▸ h))
  refine ⟨q, inferInstance, hnot, hqm, ?_⟩
  have hlow : (⊥ : Ideal B).height + 1 ≤ (maximalIdeal B).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hmB)
  have hheight : (maximalIdeal B).height = 1 := by
    rw [Ideal.height_bot, zero_add] at hlow
    exact le_antisymm (hmap ▸ hdim) hlow
  exact (maximalIdeal_height_eq_ringKrullDim (R := B)).symm.trans (congrArg WithBot.some hheight)

/-- A finite module over a complete Noetherian ring is precomplete.
The tensor-product map to the adic completion is surjective. -/
private theorem precomplete_finite_module {A M : Type*} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A) [IsAdicComplete I A] :
    IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  intro y
  obtain ⟨t, rfl⟩ := AdicCompletion.ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | tmul r m =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I A r
    refine ⟨a • m, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    exact (algebraMap_smul (AdicCompletion I A) a (AdicCompletion.of I M m)).symm
  | add x z hx hz =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hz
    exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩

/-- The actual local prime quotient is complete at its own maximal ideal
and retains finite residue, when the original ring has finite residue. -/
theorem complete_local_quotient_finite_residue {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)]
    (q : Ideal A) [q.IsPrime] [IsLocalRing (A ⧸ q)] :
    IsAdicComplete (maximalIdeal (A ⧸ q)) (A ⧸ q) ∧ Finite (ResidueField (A ⧸ q)) := by
  let B := A ⧸ q
  let Q := Ideal.Quotient.mk q
  have hQ : Function.Surjective Q := Ideal.Quotient.mk_surjective
  have : IsLocalHom Q := IsLocalHom.of_surjective Q hQ
  have hmap : (maximalIdeal A).map Q = maximalIdeal B := map_maximalIdeal_of_surjective Q hQ
  have : Module.Finite A B := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ A q).toLinearMap hQ
  constructor
  · have hPre : IsPrecomplete (maximalIdeal A) B := precomplete_finite_module _
    have hPre' : IsPrecomplete ((maximalIdeal A).map (algebraMap A B)) B :=
      IsPrecomplete.map_algebraMap_iff.mpr hPre
    have hPre'' : IsPrecomplete (maximalIdeal B) B := hmap ▸ hPre'
    exact ⟨⟩
  · refine Finite.of_surjective (ResidueField.map Q) ?_
    intro z
    obtain ⟨y, rfl⟩ := residue_surjective z
    obtain ⟨a, rfl⟩ := hQ y
    refine ⟨residue A a, ?_⟩
    simp [Q]

#print axioms exists_one_dimensional_quotient_avoiding
#print axioms complete_local_quotient_finite_residue

end LiftingCharZero.FormalArc
