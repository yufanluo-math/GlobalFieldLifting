module

public import CofinalCoefficientAdicTopology433
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Topology

@[expose] public section


noncomputable section

open scoped TensorProduct

namespace LiftingCharZero.PadicFixedDeterminant

universe u

/-- A finite module over the complete Noetherian coefficient ring is complete.
The equivalence with its completion sends each element to its own residue jet. -/
theorem finite_module_adicComplete433 {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R)
    [IsAdicComplete I R] : IsAdicComplete I M := by
  let eR := AdicCompletion.ofLinearEquiv I R
  let eM := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I M
  let g := (TensorProduct.lid R M).symm.trans
    (TensorProduct.congr eR (LinearEquiv.refl R M))
  have h1 : eR (1 : R) = 1 := by
    change (algebraMap R (AdicCompletion I R)) 1 = 1
    exact map_one _
  have hg (x : M) : g x = (1 : AdicCompletion I R) ⊗ₜ[R] x := by
    change TensorProduct.congr eR (LinearEquiv.refl R M) ((TensorProduct.lid R M).symm x) = _
    rw [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, h1]
    rfl
  have he : (fun x : M => eM (g x)) = (AdicCompletion.of I M : M → AdicCompletion I M) := by
    funext x
    rw [hg, AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
      AdicCompletion.ofTensorProduct_tmul, one_smul]
  apply AdicCompletion.of_bijective_iff.mp
  rw [← he]
  exact eM.bijective.comp g.bijective

/-- Completion at the old coefficient ideal commutes with finite extension
in the form needed for the actual coefficient tensor. -/
theorem finite_algebra_adicComplete_mapped_ideal433 {R S : Type u} [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (I : Ideal R) [IsAdicComplete I R] : IsAdicComplete (I.map (algebraMap R S)) S :=
  (IsAdicComplete.map_algebraMap_iff I S).mpr (finite_module_adicComplete433 I)

/-- The complete adic structure can be read using either of the cofinal
coefficient ideals on the same uniform ring. -/
theorem isAdicComplete_cofinal_coefficient_ideals433 {R : Type*} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    {I J : Ideal R} (hI : IsAdic I) (hIJ : I ≤ J) {n : ℕ} (hJI : J ^ n ≤ I) :
    IsAdicComplete I R ↔ IsAdicComplete J R :=
  hI.isAdicComplete_iff.trans (isAdic_of_cofinal_coefficient_ideals433 hI hIJ hJI).isAdicComplete_iff.symm

#print axioms finite_module_adicComplete433
#print axioms finite_algebra_adicComplete_mapped_ideal433
#print axioms isAdicComplete_cofinal_coefficient_ideals433

end LiftingCharZero.PadicFixedDeterminant
