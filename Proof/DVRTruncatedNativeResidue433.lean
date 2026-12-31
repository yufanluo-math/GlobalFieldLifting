module

public import DVRTruncatedCube433
public import PrincipalTruncatedMatrixLog433

@[expose] public section


/-! Compatibility of the actual cubic DVR quotient and the actual
degree-one principal-adic quotient with the DVR residue field. -/
noncomputable section

namespace LiftingAudit

open TruncatedPolynomialCube433

set_option Elab.async false
set_option maxHeartbeats 700000

variable {O k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing k]
variable (π : O) (hπ : Irreducible π)

def principalAdicResidueEquiv433 : PrincipalAdicQuotient π 1 ≃+* IsLocalRing.ResidueField O :=
  Ideal.quotEquivOfEq (by rw [pow_one]; exact hπ.maximalIdeal_eq.symm)

@[simp] theorem principalAdicResidueEquiv_mk433 (a : O) :
    principalAdicResidueEquiv433 π hπ (principalAdicMk π 1 a) = IsLocalRing.residue O a := rfl

theorem principalAdicResidueEquiv_cube433 (x : DVRTruncatedCube433.A O π) :
    principalAdicResidueEquiv433 π hπ
      (principalAdicReduce π (by decide : 1 ≤ 3) (uniformizerToPrincipalAdic433 π 3 x)) =
      DVRTruncatedCube433.residue O π hπ x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
  change DVRTruncatedCube433.mk O π a = x at ha
  rw [← ha, DVRTruncatedCube433.residue_mk]
  exact principalAdicResidueEquiv_mk433 π hπ a

theorem nativeCubicComparison_residue433
    (e₁ : IsLocalRing.ResidueField O ≃+* k)
    (e₃ : TruncatedPolynomialCube433.Ring k ≃+* DVRTruncatedCube433.A O π)
    (hResidue : ∀ z, e₁ (DVRTruncatedCube433.residue O π hπ (e₃ z)) = constantCoeff k z) :
    let E₁ := (principalAdicResidueEquiv433 π hπ).trans e₁
    ∀ z, E₁ (principalAdicReduce π (by decide : 1 ≤ 3)
      (uniformizerToPrincipalAdic433 π 3 (e₃ z))) = constantCoeff k z := by
  intro E₁ z
  exact (congrArg e₁ (principalAdicResidueEquiv_cube433 π hπ (e₃ z))).trans (hResidue z)

#print axioms principalAdicResidueEquiv_mk433
#print axioms principalAdicResidueEquiv_cube433
#print axioms nativeCubicComparison_residue433

end LiftingAudit
