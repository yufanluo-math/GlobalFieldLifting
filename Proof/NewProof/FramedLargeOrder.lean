module

public import NewProof.FramedOrder
public import NewProof.FramedBIP

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Coefficients containing a prescribed finite splitting field

The residue field used to split the constituents may be any finite
extension. The order is the actual integral closure in a common field
that also contains every conjugate of the local base field.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing LiftingAudit.NumberField LiftingAudit.WittFractionPadicBase
open scoped Padic

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F] [Module.Finite ℚ_[p] F]
    (L : Type) [Field L] [Finite L] [CharP L p]

theorem large_order :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsDiscreteValuationRing S),
      let D := ResidueField S
      let W := WittVector p D
      ∃ (_ : Finite D) (_ : CharP D p) (_ : Algebra W S) (_ : L →+* D),
        CoefficientField p F S ∧ IsAdicComplete (maximalIdeal S) S ∧
        Module.Finite W S ∧ Function.Injective (algebraMap W S) ∧
        (residue S).comp (algebraMap W S) = WittVector.constantCoeff := by
  let V := FractionRing (WittVector p L)
  let : Algebra ℚ_[p] V := wittFractionPadicAlgebra p L
  let : Module.Finite ℚ_[p] V := wittFraction_finiteDimensional p L
  obtain ⟨E,hE,aE,finiteE,hem,⟨j⟩⟩ := common_field ℚ_[p] F V
  let : Algebra ℤ_[p] E := ((algebraMap ℚ_[p] E).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let : IsScalarTower ℤ_[p] ℚ_[p] E := IsScalarTower.of_algebraMap_eq' rfl
  let S := ↥(integralClosure ℤ_[p] E)
  obtain ⟨dvr,fin,inj⟩ := actualFinitePadicFieldIntegralClosureIsFiniteDVR433 p E
  let : IsDiscreteValuationRing S := dvr
  let : Module.Finite ℤ_[p] S := fin
  obtain ⟨complete,finiteD,charD⟩ := finitePadicCoefficientDVRCompleteAndFiniteResidue433 p S inj
  let : IsAdicComplete (maximalIdeal S) S := complete
  let : Finite (ResidueField S) := finiteD
  let : CharP (ResidueField S) p := charD
  obtain ⟨i⟩ := residue_embedding p L E j
  obtain ⟨A,_,finW,_,injW,_,hr,_,_⟩ :=
    actualPadicCoefficientOrderHasTheSameResidueAsItsWittSubring433 p S inj
  refine ⟨S,inferInstance,inferInstance,dvr,finiteD,charD,A,i,?_,complete,finW,injW,hr⟩
  exact ⟨E,hE,aE,finiteE,inferInstance,inferInstance,hem,⟨RingEquiv.refl S⟩⟩

#print axioms large_order
end NewProof.Framed
