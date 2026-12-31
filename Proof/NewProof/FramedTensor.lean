module

public import NewProof.FramedBaseChange
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Ordinary tensor product for finite free coefficient change

For a finite free W-algebra S every power series over S is a finite
sum over the coefficient basis. The inverse of the natural tensor map
is built explicitly from the coordinate projections.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries
open scoped TensorProduct

variable {W S : Type*} [CommRing W] [CommRing S] [Algebra W S]
    (σ : Type*)

def extendCoeffs : MvPowerSeries σ W →ₐ[W] MvPowerSeries σ S where
  toRingHom := MvPowerSeries.map (algebraMap W S)
  commutes' x := by
    change MvPowerSeries.map (algebraMap W S) (algebraMap W (MvPowerSeries σ W) x) = _
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
    rfl

def seriesTensorMap (W S : Type*) [CommRing W] [CommRing S] [Algebra W S] (σ : Type*) :
    S ⊗[W] MvPowerSeries σ W →ₐ[S] MvPowerSeries σ S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (extendCoeffs σ) (fun _ _ => Commute.all _ _)

theorem seriesTensorMap_pure (a : S) (X : MvPowerSeries σ W) :
    seriesTensorMap W S σ (a ⊗ₜ[W] X) =
      C a * MvPowerSeries.map (algebraMap W S) X :=
  by rw [seriesTensorMap,Algebra.TensorProduct.lift_tmul]; rfl

theorem project_base_term (a : S) (X : MvPowerSeries σ W) (q : S →ₗ[W] W) :
    projectCoeffs σ q (C a * MvPowerSeries.map (algebraMap W S) X) = q a • X := by
  rw [mul_comm,projectCoeffs_mul]
  have he : projectCoeffs σ q (C a) = C (q a) := by
    classical
    apply MvPowerSeries.ext
    intro d
    change q (coeff d (C a)) = coeff d (C (q a))
    rw [coeff_C,coeff_C]
    split_ifs <;> simp
  rw [he,mul_comm,Algebra.smul_def]
  rfl

variable {I : Type*} [Fintype I] (b : Module.Basis I W S)

def splitSeries (F : MvPowerSeries σ S) : S ⊗[W] MvPowerSeries σ W :=
  ∑ i, b i ⊗ₜ[W] projectCoeffs σ (b.coord i) F

theorem seriesTensor_right : Function.RightInverse (splitSeries σ b) (seriesTensorMap W S σ) := by
  intro X
  unfold splitSeries
  rw [map_sum]
  apply MvPowerSeries.ext
  intro d
  rw [map_sum]
  refine Eq.trans ?_ (b.sum_repr (coeff d X))
  apply Finset.sum_congr rfl
  intro i _
  rw [seriesTensorMap_pure,coeff_C_mul,coeff_map,Algebra.smul_def,mul_comm]
  rfl

theorem seriesTensor_left : Function.LeftInverse (splitSeries σ b) (seriesTensorMap W S σ) := by
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp [splitSeries]
  | tmul a A =>
    rw [seriesTensorMap_pure]
    unfold splitSeries
    simp only [project_base_term, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul]
    exact congrArg (fun x : S => x ⊗ₜ[W] A) (b.sum_repr a)
  | add A B ha hb =>
    rw [map_add]
    simp only [splitSeries,map_add,TensorProduct.tmul_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb

variable [Module.Free W S] [Module.Finite W S]

def seriesTensor (W S : Type*) [CommRing W] [CommRing S] [Algebra W S]
    [Module.Free W S] [Module.Finite W S] (σ : Type*) :
    S ⊗[W] MvPowerSeries σ W ≃ₐ[S] MvPowerSeries σ S := by
  classical
  let b := Module.Free.chooseBasis W S
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex W S)
  exact AlgEquiv.ofBijective (seriesTensorMap W S σ)
    ⟨(seriesTensor_left σ b).injective,(seriesTensor_right σ b).surjective⟩

theorem seriesTensor_apply (a : S) (X : MvPowerSeries σ W) :
    seriesTensor W S σ (a ⊗ₜ[W] X) = C a * MvPowerSeries.map (algebraMap W S) X :=
  seriesTensorMap_pure σ a X

#print axioms seriesTensor
end NewProof.Framed
