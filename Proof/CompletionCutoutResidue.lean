module

public import AdicResidueBase
public import SelectedAdicCenter
public import FunctionFieldRestrictedLocalization
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section


noncomputable section

namespace LiftingAudit.CompletionCutoutResidue

open IsDedekindDomain IsLocalRing GroundTheory.ProfCoh Algebra AdicPrimeNorm

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K

local instance : Algebra K Ω :=
  IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))

local instance : IsScalarTower K F Ω :=
  IntermediateField.isScalarTower (R := K) (separableClosure F (AlgebraicClosure F))

local instance : Algebra A Ω := ((algebraMap K Ω).comp (algebraMap A K)).toAlgebra

local instance : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq' rfl

variable (w : ValuationSubring (SeparableClosure (v.adicCompletion K)))
variable (hw : w.comap (algebraMap (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K))) = v.adicCompletionIntegers K)

include hw in
theorem baseIntegral_mem (a : A) : algebraMap A Ω a ∈ w := by
  have h : (algebraMap A O a : F) = algebraMap K F (algebraMap A K a) := rfl
  have h' := (baseMap K v w hw (algebraMap A O a)).property
  change algebraMap F Ω (algebraMap A O a : F) ∈ w at h'
  rw [h, ← IsScalarTower.algebraMap_apply] at h'
  exact h'

include hw in
private theorem integral_mem {x : Ω} (hx : IsIntegral A x) : x ∈ w := by
  let f : A →+* w := (algebraMap A Ω).codRestrict w.toSubring (baseIntegral_mem K v w hw)
  let : Algebra A w := f.toAlgebra
  let : IsScalarTower A w Ω := IsScalarTower.of_algebraMap_eq' rfl
  have h : w.valuation.Integers w :=
    ⟨Subtype.val_injective, w.valuation_le_one, fun {_} hx' =>
      ⟨⟨_, w.mem_of_valuation_le_one _ hx'⟩, rfl⟩⟩
  exact w.mem_of_valuation_le_one x (h.mem_of_integral (hx.tower_top (A := w)))

variable (B L : Type u) [CommRing B] [Field L] [Algebra A B] [Algebra A L] [Algebra K L]
  [Algebra B L] [IsScalarTower A B L] [IsScalarTower A K L] [IsIntegralClosure B A L]

/-- The finite cutout's actual integral closure embeds inside the
    valuation ring of the local separable closure. -/
def integralMap (j : L →ₐ[K] Ω) : B →+* w :=
  (j.toRingHom.comp (algebraMap B L)).codRestrict w.toSubring (fun b => by
    have hb : IsIntegral A (algebraMap B L b) :=
      (IsIntegralClosure.isIntegral A L b).algebraMap
    exact integral_mem K v w hw (hb.map j))

def cutoutResidue (j : L →ₐ[K] Ω) : B →+* ResidueField w :=
  (residue w).comp (integralMap K v w hw B L j)

theorem integralMap_base (j : L →ₐ[K] Ω) (a : A) :
    integralMap K v w hw B L j (algebraMap A B a) =
      baseMap K v w hw (algebraMap A O a) := by
  apply Subtype.ext
  change j (algebraMap B L (algebraMap A B a)) =
    algebraMap F Ω (algebraMap A O a : F)
  rw [← IsScalarTower.algebraMap_apply A B L, IsScalarTower.algebraMap_apply A K L,
    j.commutes]
  rfl

/-- The actual residue map induced by the completion embedding
    commutes with the canonical base completion reduction. -/
theorem cutoutResidue_base (j : L →ₐ[K] Ω) :
    (cutoutResidue K v w hw B L j).comp (algebraMap A B) =
      (baseResidueMap K v w hw).comp (AdicPrimeNorm.reduction (K := K) v) := by
  ext a
  change residue w (integralMap K v w hw B L j (algebraMap A B a)) =
    ResidueField.map (baseMap K v w hw) (residue O (algebraMap A O a))
  rw [integralMap_base, ResidueField.map_residue]

variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
/-- On the finite cutout, residue intertwines localization of an
    actual local automorphism and its action on the local residue
    field. -/
theorem cutoutResidue_action (j : L →ₐ[K] Ω) (g : w.decompositionSubgroup F) (b : B) :
    cutoutResidue K v w hw B L j (galRestrict A K L B (decompHom F j g.1) b) =
      g • cutoutResidue K v w hw B L j b := by
  change residue w (integralMap K v w hw B L j (galRestrict A K L B (decompHom F j g.1) b)) =
    g • residue w (integralMap K v w hw B L j b)
  rw [← ResidueField.residue_smul]
  congr 1
  apply Subtype.ext
  change j (algebraMap B L (galRestrict A K L B (decompHom F j g.1) b)) =
    g.1 (j (algebraMap B L b))
  rw [algebraMap_galRestrict_apply, decompHom_apply]

/-- Reframe the actual finite completion embedding to have the
    specified upper prime as its center. -/
theorem exists_centered_embedding (j : L →ₐ[K] Ω) (selected : Ideal.primesOver v.asIdeal B) :
    ∃ c : L ≃ₐ[K] L,
      RingHom.ker (cutoutResidue K v w hw B L (j.comp c.toAlgHom)) = selected.1 := by
  obtain ⟨c, hc⟩ := SelectedAdicCenter.exists_reframed_reduction A B K L v
    (cutoutResidue K v w hw B L j) (baseResidueMap K v w hw)
    (cutoutResidue_base K v w hw B L j) selected
  refine ⟨c, ?_⟩
  have e : cutoutResidue K v w hw B L (j.comp c.toAlgHom) =
      (cutoutResidue K v w hw B L j).comp (galRestrict A K L B c).toRingHom := by
    ext b
    change residue w (integralMap K v w hw B L (j.comp c.toAlgHom) b) =
      residue w (integralMap K v w hw B L j (galRestrict A K L B c b))
    congr 1
    apply Subtype.ext
    change j (c (algebraMap B L b)) = j (algebraMap B L (galRestrict A K L B c b))
    rw [algebraMap_galRestrict_apply]
  rwa [e]

#print axioms cutoutResidue_base
#print axioms cutoutResidue_action
#print axioms exists_centered_embedding

end LiftingAudit.CompletionCutoutResidue
