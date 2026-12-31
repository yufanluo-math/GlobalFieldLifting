module

public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section


noncomputable section

open scoped TensorProduct

namespace LiftingCharZero.PadicFixedDeterminant

open Algebra.TensorProduct

variable {R S k B : Type*} [CommRing R] [CommRing S] [CommRing k] [CommRing B]
variable [Algebra R S] [Algebra R k] [Algebra S k] [IsScalarTower R S k] [Algebra R B]

/-- Extending coefficients along a compatible map with the same residue
field and then taking the actual special-fibre quotient agrees with taking
that quotient over the original coefficients. -/
def specialFibreEquivAfterCoefficientBaseChange
    (hR : Function.Surjective (algebraMap R k)) (hS : Function.Surjective (algebraMap S k)) :
    ((S ⊗[R] B) ⧸ (RingHom.ker (algebraMap S k)).map (algebraMap S (S ⊗[R] B))) ≃+*
      (B ⧸ (RingHom.ker (algebraMap R k)).map (algebraMap R B)) := by
  let I := RingHom.ker (algebraMap R k)
  let J := RingHom.ker (algebraMap S k)
  let A := S ⊗[R] B
  let eR : (R ⧸ I) ≃ₐ[R] k :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) hR
  let eS : (S ⧸ J) ≃ₐ[S] k :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId S k) hS
  exact (quotIdealMapEquivQuotTensor A J).toRingEquiv.trans
    ((Algebra.TensorProduct.congr eS (AlgEquiv.refl : A ≃ₐ[S] A)).toRingEquiv.trans
      ((cancelBaseChange R S S k B).toRingEquiv.trans
        ((Algebra.TensorProduct.congr eR (AlgEquiv.refl : B ≃ₐ[R] B)).symm.toRingEquiv.trans
          (quotIdealMapEquivQuotTensor B I).symm.toRingEquiv)))

omit [CommRing k] [Algebra R k] [Algebra S k] [IsScalarTower R S k] in
/-- Flatness of an identified faithfully flat coefficient extension yields
flatness over the original coefficients. -/
theorem flat_of_equiv_after_faithful_coefficient_baseChange
    {C : Type*} [CommRing C] [Algebra S C] [Module.FaithfullyFlat R S] [Module.Flat S C]
    (e : (S ⊗[R] B) ≃ₐ[S] C) : Module.Flat R B := by
  let : Module.Flat S (S ⊗[R] B) := Module.Flat.of_linearEquiv e.toLinearEquiv
  exact Module.Flat.of_flat_tensorProduct R B S

#print axioms specialFibreEquivAfterCoefficientBaseChange
#print axioms flat_of_equiv_after_faithful_coefficient_baseChange

end LiftingCharZero.PadicFixedDeterminant
