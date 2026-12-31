module

public import NewProof.FramedTensor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The actual presentation after scalar extension

The extended ideal in the new power series ring presents the ordinary
coefficient tensor product. The equality on the original series will be
used to retain the generator matrices and continuity.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Algebra.TensorProduct
open scoped TensorProduct

variable {W S B σ : Type*} [CommRing W] [CommRing S] [Algebra W S]
    [Module.Free W S] [Module.Finite W S]
    [CommRing B] [Algebra W B]

abbrev extendedQuotient (S : Type*) [CommRing S] [Algebra W S]
    (J : Ideal (MvPowerSeries σ W)) :=
  MvPowerSeries σ S ⧸ J.map (MvPowerSeries.map (algebraMap W S))

theorem extended_ideal (S : Type*) [CommRing S] [Algebra W S] [Module.Free W S]
    [Module.Finite W S] (J : Ideal (MvPowerSeries σ W)) :
    J.map (MvPowerSeries.map (algebraMap W S)) =
      (J.map (includeRight (R := W) (A := S))).map (seriesTensor W S σ).toRingEquiv.toRingHom := by
  let g : MvPowerSeries σ W →+* S ⊗[W] MvPowerSeries σ W := includeRight.toRingHom
  let f := (seriesTensor W S σ).toRingEquiv.toRingHom
  have he : f.comp g = MvPowerSeries.map (algebraMap W S) := by
    apply RingHom.ext
    intro x
    change seriesTensor W S σ ((1:S) ⊗ₜ[W] x) = _
    rw [seriesTensor_apply,map_one,one_mul]
  change _ = (J.map g).map f
  rw [Ideal.map_map,he]

def seriesTensorQuotient (S : Type*) [CommRing S] [Algebra W S] [Module.Free W S]
    [Module.Finite W S] (J : Ideal (MvPowerSeries σ W)) :
    S ⊗[W] (MvPowerSeries σ W ⧸ J) ≃ₐ[S] extendedQuotient S J :=
  (tensorQuotientEquiv S _ S J).trans
    (Ideal.quotientEquivAlg _ _ (seriesTensor W S σ) (extended_ideal S J))

theorem seriesTensorQuotient_apply (J : Ideal (MvPowerSeries σ W))
    (a : S) (x : MvPowerSeries σ W) :
    seriesTensorQuotient S J (a ⊗ₜ[W] Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk _ (C a * MvPowerSeries.map (algebraMap W S) x) := by
  rw [seriesTensorQuotient,AlgEquiv.trans_apply]
  change Ideal.quotientEquivAlg _ _ (seriesTensor W S σ) (extended_ideal S J)
    (Ideal.Quotient.mk _ (a ⊗ₜ[W] x)) = _
  exact congrArg (Ideal.Quotient.mk _) (seriesTensor_apply σ a x)

def actualTensor (S : Type*) [CommRing S] [Algebra W S] [Module.Free W S]
    [Module.Finite W S] {e : MvPowerSeries σ W →ₐ[W] B} (he : Function.Surjective e) :
    S ⊗[W] B ≃ₐ[S] extendedQuotient S (RingHom.ker e) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (Ideal.quotientKerAlgEquivOfSurjective he).symm).trans (seriesTensorQuotient S _)

theorem actualTensor_apply {e : MvPowerSeries σ W →ₐ[W] B} (he : Function.Surjective e)
    (a : S) (x : MvPowerSeries σ W) :
    actualTensor S he (a ⊗ₜ[W] e x) =
      Ideal.Quotient.mk _ (C a * MvPowerSeries.map (algebraMap W S) x) := by
  change seriesTensorQuotient S (RingHom.ker e)
    (a ⊗ₜ[W] (Ideal.quotientKerAlgEquivOfSurjective he).symm (e x)) = _
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply,seriesTensorQuotient_apply]

def intoExtended (S : Type*) [CommRing S] [Algebra W S] [Module.Free W S]
    [Module.Finite W S] {e : MvPowerSeries σ W →ₐ[W] B} (he : Function.Surjective e) :
    B →+* extendedQuotient S (RingHom.ker e) :=
  (actualTensor S he).toRingEquiv.toRingHom.comp (includeRight (R := W) (A := S)).toRingHom

theorem intoExtended_apply (S : Type*) [CommRing S] [Algebra W S] [Module.Free W S]
    [Module.Finite W S] {e : MvPowerSeries σ W →ₐ[W] B} (he : Function.Surjective e)
    (x : MvPowerSeries σ W) :
    intoExtended S he (e x) = Ideal.Quotient.mk _ (MvPowerSeries.map (algebraMap W S) x) := by
  change actualTensor S he ((1:S) ⊗ₜ[W] e x) = _
  rw [actualTensor_apply,map_one,one_mul]

#print axioms intoExtended_apply
end NewProof.Framed
