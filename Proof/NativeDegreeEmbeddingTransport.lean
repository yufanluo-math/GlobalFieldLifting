module

public import GroundTheory.LocalFields.MaximalUnramified
public import GroundTheory.ProfiniteCohomology.RestrictedRamification.LocalMaps

@[expose] public section


/-! Changing local or global algebraic-closure models does not change
the unramified degree or the literal restriction along the same embedding. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField GroundTheory.LocalField.Abstract.ProfiniteInteger
  ValuativeRel

set_option maxSynthPendingDepth 1
set_option maxHeartbeats 700000

section Degree

variable {K Ω Ω' : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω']
  [HasUnramifiedRoots K Ω] [HasUnramifiedRoots K Ω']

theorem unramifiedDegree_autCongr (e : Ω ≃ₐ[K] Ω') (φ : Gal(Ω/K)) :
    unramifiedDegree K Ω' (e.autCongr φ) = unramifiedDegree K Ω φ := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext j
  change unramifiedCoord K (e.autCongr φ) j = unramifiedCoord K φ j
  let a := (unramifiedCoord K φ j).val
  have hcast : (a : ZMod j) = unramifiedCoord K φ j := ZMod.natCast_zmod_val _
  refine ((natCast_eq_unramifiedCoord_iff_forall (e.autCongr φ) j a).mpr ?_).symm.trans hcast
  intro ζ hζ
  have hζ' := congrArg e.symm hζ
  rw [map_pow, map_one] at hζ'
  have hφ := (natCast_eq_unramifiedCoord_iff_forall φ j a).mp hcast _ hζ'
  change e (φ (e.symm ζ)) = ζ ^ Nat.card 𝓀[K] ^ a
  rw [hφ, map_pow, e.apply_symm_apply]

end Degree

section Embedding

variable {K F E E' Ω Ω' : Type} [Field K] [Field F] [Field E] [Field E'] [Field Ω] [Field Ω']
  [Algebra K F] [Algebra K E] [Algebra K E'] [Algebra F Ω] [Algebra F Ω']
  [Algebra K Ω] [Algebra K Ω'] [IsScalarTower K F Ω] [IsScalarTower K F Ω']
  [Normal K E] [Normal K E']

/-- The local-to-global homomorphism for the transported embedding
is exactly the original homomorphism in the two new field models. -/
theorem decompHom_autCongr_of_commutes
    (e : E ≃ₐ[K] E') (f : Ω ≃ₐ[F] Ω') (ι : E →ₐ[K] Ω) (ι' : E' →ₐ[K] Ω')
    (hι : ∀ x : E, ι' (e x) = f (ι x)) (φ : Gal(Ω/F)) :
    decompHom F ι' (f.autCongr φ) = e.autCongr (decompHom F ι φ) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  apply ι'.injective
  have h₁ : (f.autCongr φ) (ι' (e x)) = f (φ (ι x)) := by
    rw [hι]
    change f (φ (f.symm (f (ι x)))) = f (φ (ι x))
    rw [f.symm_apply_apply]
  have h₂ : (e.autCongr (decompHom F ι φ)) (e x) = e (decompHom F ι φ x) := by
    change e (decompHom F ι φ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  calc
    ι' (decompHom F ι' (f.autCongr φ) (e x)) = f (φ (ι x)) :=
      (decompHom_apply ι' (f.autCongr φ) (e x)).trans h₁
    _ = f (ι (decompHom F ι φ x)) := congrArg f (decompHom_apply ι φ x).symm
    _ = ι' (e (decompHom F ι φ x)) := (hι _).symm
    _ = ι' ((e.autCongr (decompHom F ι φ)) (e x)) := congrArg ι' h₂.symm

#print axioms unramifiedDegree_autCongr
#print axioms decompHom_autCongr_of_commutes

end Embedding

end LiftingAudit
