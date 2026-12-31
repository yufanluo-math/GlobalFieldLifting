module

public import ContinuousFixedDeterminantQuotient433
public import PadicFixedDeterminantSpecialization433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix

variable {W R A k G n : Type*}
variable [CommRing W] [CommRing R] [CommRing A] [CommRing k]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace A]
variable [Group G] [Fintype n] [DecidableEq n]

/-- Restrict a representing map for the framed functor to the actual
determinant quotient. The unique map retains both the coefficient and
residue diagrams. This applies in particular to each Artin coefficient
object in the fixed-determinant problem. -/
theorem fixedDeterminantArtin_of_framed433
    (iR : W →+* R) (iA : W →+* A) (rR : R →+* k) (rA : A →+* k)
    (ψ : G →* Wˣ) (U : G →* GL n R) (ρ : G →* GL n A)
    (hρ : GeneralLinearGroup.det.comp ρ = (Units.map iA.toMonoidHom).comp ψ)
    (h : ∃! f : R →+* A, Continuous f ∧ f.comp iR = iA ∧
      rA.comp f = rR ∧ (GeneralLinearGroup.map f).comp U = ρ) :
    let δ := (Units.map iR.toMonoidHom).comp ψ
    let q := Ideal.Quotient.mk (determinantRelationIdeal U δ)
    ∀ rQ : (R ⧸ determinantRelationIdeal U δ) →+* k, rQ.comp q = rR →
      ∃! f : (R ⧸ determinantRelationIdeal U δ) →+* A, Continuous f ∧
        f.comp (q.comp iR) = iA ∧ rA.comp f = rQ ∧
        (GeneralLinearGroup.map f).comp ((GeneralLinearGroup.map q).comp U) = ρ := by
  dsimp only
  let δ := (Units.map iR.toMonoidHom).comp ψ
  let I := determinantRelationIdeal U δ
  let q := Ideal.Quotient.mk I
  intro rQ hrQ
  obtain ⟨f, ⟨hfC, hfW, hfres, hfρ⟩, hfuniq⟩ := h
  have hfδ : GeneralLinearGroup.det.comp ((GeneralLinearGroup.map f).comp U) =
      (Units.map f).comp δ := by
    rw [hfρ, hρ]
    apply MonoidHom.ext
    intro g
    change Units.map iA.toMonoidHom (ψ g) =
      Units.map f.toMonoidHom (Units.map iR.toMonoidHom (ψ g))
    apply Units.ext
    exact (DFunLike.congr_fun hfW (ψ g).val).symm
  let fQ := Ideal.Quotient.lift I f ((determinantRelationIdeal_le_ker_iff U δ f).mpr hfδ)
  have hfQ : fQ.comp q = f := rfl
  have hq := (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap
  have cQ : Continuous fQ := hq.continuous_iff.mpr hfC
  refine ⟨fQ, ⟨cQ, ?_, ?_, ?_⟩, ?_⟩
  · rw [← RingHom.comp_assoc, hfQ, hfW]
  · apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (DFunLike.congr_fun hfres y).trans (DFunLike.congr_fun hrQ y).symm
  · rw [map_representation_comp, hfQ, hfρ]
  · rintro g ⟨hgC, hgW, hgres, hgρ⟩
    have hg : g.comp q = f := hfuniq _ ⟨hgC.comp hq.continuous, by
      rw [RingHom.comp_assoc, hgW], by
      rw [← RingHom.comp_assoc, hgres, hrQ], by
      rw [← map_representation_comp, hgρ]⟩
    apply RingHom.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun hg x

#print axioms fixedDeterminantArtin_of_framed433

end LiftingCharZero.PadicFixedDeterminant
