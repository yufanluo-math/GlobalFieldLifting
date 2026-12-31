module

public import CompleteNormalizationCore
public import FinitePadicCoefficientDVRProvidesItsOwnWittBase433

@[expose] public section


noncomputable section

open scoped Padic
open IsLocalRing

namespace LiftingAudit.NumberField

set_option quotPrecheck false

variable (p : ℕ) [Fact p.Prime]
variable (E : Type) [Field E] [Algebra ℚ_[p] E] [Module.Finite ℚ_[p] E]
  [Algebra ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]

local notation "R" => ↥(integralClosure ℤ_[p] E)

/-- The literal integral closure in the original finite p-adic field is
the finite coefficient DVR. All maps are its canonical inclusion maps. -/
theorem actualFinitePadicFieldIntegralClosureIsFiniteDVR433 :
    IsDiscreteValuationRing R ∧ Module.Finite ℤ_[p] R ∧
      Function.Injective (algebraMap ℤ_[p] R) := by
  refine ⟨GlobalTheory.FormalIsogeny.isDiscreteValuationRing_integralClosure ℤ_[p] ℚ_[p] E,
    GlobalTheory.FormalIsogeny.finite_integralClosure ℤ_[p] ℚ_[p] E, ?_⟩
  intro x y h
  have hinj : Function.Injective (algebraMap ℤ_[p] E) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] E]
    exact (algebraMap ℚ_[p] E).injective.comp (IsFractionRing.injective ℤ_[p] ℚ_[p])
  exact hinj (by simpa only [IsScalarTower.algebraMap_apply ℤ_[p] R E] using congrArg (algebraMap R E) h)

/-- The actual finite p-adic coefficient field, including one chosen as a
common normal extension, gives its literal integral closure the finite
Witt coefficient structure with unchanged residue. -/
theorem actualFinitePadicFieldHasAWittSubringWithItsOwnResidue433 :
    ∃ (h : IsDiscreteValuationRing R),
      letI := h
      let k := ResidueField R
      let W := WittVector p k
      ∃ (_ : Finite k) (_ : CharP k p) (A : Algebra W R) (t : R),
        letI := A
        Module.Finite W R ∧ Function.Injective (algebraMap W R) ∧
        Function.Surjective (residue R) ∧
        (residue R).comp (algebraMap W R) = (WittVector.constantCoeff : W →+* k) ∧
        algebraMap W R (p : W) ∈ maximalIdeal R ∧
        RingHom.ker (residue R) = Ideal.span {t} := by
  obtain ⟨hdvr, hfin, hj⟩ := actualFinitePadicFieldIntegralClosureIsFiniteDVR433 p E
  let : IsDiscreteValuationRing R := hdvr
  let : Module.Finite ℤ_[p] R := hfin
  exact ⟨hdvr, finitePadicCoefficientDVRProvidesItsOwnWittBase433 p R hj⟩

#print axioms actualFinitePadicFieldIntegralClosureIsFiniteDVR433
#print axioms actualFinitePadicFieldHasAWittSubringWithItsOwnResidue433

end LiftingAudit.NumberField
