module

public import AdicPrimeNorm
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


noncomputable section

namespace LiftingAudit.CompletionCutoutResidue

open IsDedekindDomain IsLocalRing Algebra AdicPrimeNorm

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "O" => v.adicCompletionIntegers K

variable (w : _root_.ValuationSubring (SeparableClosure (v.adicCompletion K)))
variable (hw : w.comap (algebraMap (v.adicCompletion K)
    (SeparableClosure (v.adicCompletion K))) = v.adicCompletionIntegers K)

/-- Restriction of the base completion's ring of integers to the given
    valuation ring of the separable closure. -/
def baseMap : O →+* w where
  toFun a := ⟨algebraMap F Ω (a : F), by
    have ha : (a : F) ∈ ValuationSubring.comap w (algebraMap F Ω) := hw.symm ▸ a.property
    exact ValuationSubring.mem_comap.mp ha⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' a b := Subtype.ext (map_add _ (a : F) (b : F))
  map_mul' a b := Subtype.ext (map_mul _ (a : F) (b : F))

instance baseMap_isLocalHom : IsLocalHom (baseMap K v w hw) where
  map_nonunit x hx := by
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy : algebraMap F Ω (x : F) * (y : Ω) = 1 := congrArg Subtype.val hy
    have hx0 : (x : F) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at hxy
      exact zero_ne_one hxy
    have hinverse : algebraMap F Ω ((x : F)⁻¹) = (y : Ω) := by
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right hxy
    have hcomap : (x : F)⁻¹ ∈ ValuationSubring.comap w (algebraMap F Ω) :=
      ValuationSubring.mem_comap.mpr (hinverse.symm ▸ y.property)
    have hmove (x₀ : F) (h₀ : x₀ ∈ ValuationSubring.comap w (algebraMap F Ω)) :
        x₀ ∈ O := hw ▸ h₀
    have hmem : (x : F)⁻¹ ∈ O := hmove _ hcomap
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : F)⁻¹, hmem⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩

def baseResidueMap : ResidueField O →+* ResidueField w :=
  ResidueField.map (baseMap K v w hw)

#print axioms baseResidueMap

end LiftingAudit.CompletionCutoutResidue
