module

public import GlobalProof.CompactGalois
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section


/-!
# Galois groups on algebraic and separable closures

Restriction to the separable closure is a homeomorphism even over
an imperfect field. The extension above it is purely inseparable.
-/
noncomputable section
namespace GlobalProof.FF.LocalClosure
variable (F : Type) [Field F]

abbrev Sep := separableClosure F (AlgebraicClosure F)

local notation "L" => AlgebraicClosure F
local notation "G" => Gal(L/F)
local notation "S" => Sep F

theorem restriction_bijective :
    Function.Bijective (AlgEquiv.restrictNormalHom S : G →* Gal(S/F)) := by
  refine ⟨?_,fun g => ⟨g.liftNormal L, g.restrict_liftNormal L⟩⟩
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have fixed : ∀ y : S, g.toRingEquiv (algebraMap S L y) = algebraMap S L y := by
    intro y
    have h := AlgEquiv.restrictNormal_commutes g S y
    change algebraMap S L (AlgEquiv.restrictNormalHom S g y) = g (algebraMap S L y) at h
    rw [hg] at h
    exact h.symm
  let g' : Gal(L/S) := AlgEquiv.ofRingEquiv fixed
  have he : g'.toAlgHom = AlgHom.id S L := Subsingleton.elim _ _
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

def restriction : G ≃* Gal(S/F) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom S) (restriction_bijective F)

theorem restriction_continuous : Continuous (restriction F) := by
  exact InfiniteGalois.restrictNormalHom_continuous S

theorem extension_continuous : Continuous (restriction F).symm := by
  let : CompactSpace G := ag_compact F
  have hc : Continuous (restriction F).toEquiv := restriction_continuous F
  exact hc.homeoOfEquivCompactToT2.symm.continuous

theorem extension_apply (g : Gal(S/F)) (y : S) :
    (restriction F).symm g ((Sep F).val y) = (Sep F).val (g y) := by
  have h := AlgEquiv.restrictNormal_commutes ((restriction F).symm g) S y
  change (Sep F).val ((restriction F) ((restriction F).symm g) y) =
    (restriction F).symm g ((Sep F).val y) at h
  rw [(restriction F).apply_symm_apply] at h
  exact h.symm

#print axioms restriction_bijective
#print axioms restriction_continuous
#print axioms extension_continuous
#print axioms extension_apply
end GlobalProof.FF.LocalClosure
end
