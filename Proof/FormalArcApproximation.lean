module

public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 170000

variable {σ W O B : Type*} [CommRing W] [CommRing O] [CommRing B]
variable [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [UniformSpace O] [IsTopologicalRing O] [IsUniformAddGroup O]
variable [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
variable [UniformSpace B] [IsTopologicalRing B] [IsUniformAddGroup B]
variable [CompleteSpace B] [T2Space B] [IsLinearTopology B B]

variable (f : MvPowerSeries σ W)
variable (ι : W →+* O) (a : σ → O) (cι : Continuous ι) (ha : HasEval a)
variable (κ : W →+* B) (arc : σ → B) (cκ : Continuous κ) (harc : HasEval arc)

include cι ha cκ harc in
/-- Evaluating a mixed-characteristic lift or a characteristic-p arc
has the same image in any common Hausdorff coefficient quotient when
their coefficient maps and their coordinates agree there. -/
theorem compare_formal_arc_evaluations {T : Type*} [CommRing T] [TopologicalSpace T] [T2Space T]
    (red : O →+* T) (cut : B →+* T) (cred : Continuous red) (ccut : Continuous cut)
    (coeff : red.comp ι = cut.comp κ) (coords : ∀ i, red (a i) = cut (arc i)) :
    red (eval₂ ι a f) = cut (eval₂ κ arc f) := by
  let L := red.comp (eval₂Hom cι ha)
  let R := cut.comp (eval₂Hom cκ harc)
  have cL : Continuous L := cred.comp (by
    rw [coe_eval₂Hom]
    exact continuous_eval₂ cι ha)
  have cR : Continuous R := ccut.comp (by
    rw [coe_eval₂Hom]
    exact continuous_eval₂ cκ harc)
  have he : L.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      R.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change red (eval₂Hom cι ha (MvPolynomial.C r : MvPolynomial σ W)) =
        cut (eval₂Hom cκ harc (MvPolynomial.C r : MvPolynomial σ W))
      simpa only [coe_eval₂Hom, MvPolynomial.coe_C, eval₂_C, RingHom.comp_apply] using
        DFunLike.congr_fun coeff r
    · intro i
      change red (eval₂Hom cι ha (MvPolynomial.X i : MvPolynomial σ W)) =
        cut (eval₂Hom cκ harc (MvPolynomial.X i : MvPolynomial σ W))
      simpa only [coe_eval₂Hom, MvPolynomial.coe_X, eval₂_X] using coords i
  have heval := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries.equalizer cL cR
    (funext (fun x => DFunLike.congr_fun he x))
  simpa only [L, R, RingHom.comp_apply, coe_eval₂Hom] using congrFun heval f

include cι ha cκ harc in
/-- A supplied formal arc on the special fibre gives an approximate
root modulo the ramification ideal at the lifted coordinates. -/
theorem lifted_arc_vanishes_mod_ideal (I : Ideal O)
    [TopologicalSpace (O ⧸ I)] [T2Space (O ⧸ I)]
    (cut : B →+* O ⧸ I) (cred : Continuous (Ideal.Quotient.mk I)) (ccut : Continuous cut)
    (coeff : (Ideal.Quotient.mk I).comp ι = cut.comp κ)
    (coords : ∀ i, Ideal.Quotient.mk I (a i) = cut (arc i))
    (zero : eval₂ κ arc f = 0) :
    eval₂ ι a f ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [compare_formal_arc_evaluations f ι a cι ha κ arc cκ harc (Ideal.Quotient.mk I)
    cut cred ccut coeff coords, zero, map_zero]

#print axioms compare_formal_arc_evaluations
#print axioms lifted_arc_vanishes_mod_ideal

end LiftingCharZero.PadicFixedDeterminant
