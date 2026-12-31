module

public import PadicFixedDeterminantSpecialization433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix

variable {S k A B C G n : Type*}
  [CommRing S] [CommRing k] [CommRing A] [CommRing B] [CommRing C]
  [Algebra S A] [Algebra S B] [Algebra S C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [Group G] [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n]

/-- Literal continuous framed representations with a specified determinant
and specified reduction. -/
abbrev FramedFixedDetRep433 (ψ : G →* Sˣ) (barρ : G →* GL n k) (rA : A →+* k) :=
  {ρ : G →* GL n A // Continuous ρ ∧
    GeneralLinearGroup.det.comp ρ = (Units.map (algebraMap S A)).comp ψ ∧
    (GeneralLinearGroup.map rA).comp ρ = barρ}

variable {ψ : G →* Sˣ} {barρ : G →* GL n k}
  {rA : A →+* k} {rB : B →+* k} {rC : C →+* k}

/-- A continuous coefficient map fixing the residue frame acts on the
actual representation by applying it entry by entry. -/
def framedFixedDetRep_map433 (f : A →ₐ[S] B) (cf : Continuous f)
    (hf : rB.comp f.toRingHom = rA) (ρ : FramedFixedDetRep433 ψ barρ rA) :
    FramedFixedDetRep433 ψ barρ rB := by
  refine ⟨(GeneralLinearGroup.map f.toRingHom).comp ρ.val,
    map_representation_continuous f.toRingHom cf ρ.val ρ.property.1, ?_, ?_⟩
  · rw [map_representation_determinant _ _ _ ρ.property.2.1]
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact f.commutes (ψ g).val
  · rw [map_representation_comp, hf, ρ.property.2.2]

@[simp] theorem framedFixedDetRep_map_val433 (f : A →ₐ[S] B) (cf : Continuous f)
    (hf : rB.comp f.toRingHom = rA) (ρ : FramedFixedDetRep433 ψ barρ rA) :
    (framedFixedDetRep_map433 f cf hf ρ).val = (GeneralLinearGroup.map f.toRingHom).comp ρ.val :=
  rfl

theorem framedFixedDetRep_map_comp433
    (f : A →ₐ[S] B) (g : B →ₐ[S] C) (cf : Continuous f) (cg : Continuous g)
    (hf : rB.comp f.toRingHom = rA) (hg : rC.comp g.toRingHom = rB)
    (ρ : FramedFixedDetRep433 ψ barρ rA) :
    framedFixedDetRep_map433 g cg hg (framedFixedDetRep_map433 f cf hf ρ) =
      framedFixedDetRep_map433 (g.comp f) (cg.comp cf)
        (show rC.comp (g.comp f).toRingHom = rA by
          change rC.comp (g.toRingHom.comp f.toRingHom) = rA
          rw [← RingHom.comp_assoc, hg, hf]) ρ := by
  apply Subtype.ext
  exact map_representation_comp f.toRingHom g.toRingHom ρ.val

#print axioms framedFixedDetRep_map433
#print axioms framedFixedDetRep_map_comp433

end LiftingCharZero.PadicFixedDeterminant
