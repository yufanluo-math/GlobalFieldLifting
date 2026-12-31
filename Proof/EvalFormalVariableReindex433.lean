module

public import SelectedFormalVariableReindex433
public import Mathlib.RingTheory.MvPowerSeries.Evaluation

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Filter MvPowerSeries

variable {σ τ R S : Type*} [CommRing R] [CommRing S]
variable [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
variable [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
variable [CompleteSpace S] [IsLinearTopology S S] [T2Space S]

omit [IsTopologicalRing R] [IsUniformAddGroup R] in
private theorem continuous_renameEquiv433 (e : σ ≃ τ) :
    Continuous (renameEquiv R e) := by
  apply continuous_pi
  intro m
  obtain ⟨d, rfl⟩ := (Finsupp.domCongr e).surjective m
  change Continuous (fun f : MvPowerSeries σ R => coeff (Finsupp.domCongr e d) (renameEquiv R e f))
  simp_rw [coeff_renameEquiv_domCongr433]
  exact MvPowerSeries.WithPiTopology.continuous_coeff R d

/-- Reindexing the actual variables commutes with evaluation at a
convergent coordinate tuple. -/
theorem eval₂_renameEquiv433 [Finite σ] (e : σ ≃ τ) (φ : R →+* S) (hφ : Continuous φ)
    (x : τ → S) (hx : HasEval x) (f : MvPowerSeries σ R) :
    eval₂ φ x (renameEquiv R e f) = eval₂ φ (x ∘ e) f := by
  have hx' : HasEval (x ∘ e) := by
    refine ⟨fun i => hx.hpow (e i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  let L := (eval₂Hom hφ hx).comp (renameEquiv R e).toRingHom
  let E := eval₂Hom hφ hx'
  have cL : Continuous L := by
    change Continuous ((eval₂Hom hφ hx) ∘ renameEquiv R e)
    rw [coe_eval₂Hom]
    exact (continuous_eval₂ hφ hx).comp (continuous_renameEquiv433 e)
  have cE : Continuous E := by
    dsimp only [E]
    rw [coe_eval₂Hom]
    exact continuous_eval₂ hφ hx'
  have hpoly : L.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      E.comp MvPolynomial.coeToMvPowerSeries.ringHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change eval₂Hom hφ hx (rename e (MvPolynomial.C r : MvPolynomial σ R)) =
        eval₂Hom hφ hx' (MvPolynomial.C r : MvPolynomial σ R)
      simp only [MvPolynomial.coe_C, rename_C, coe_eval₂Hom, eval₂_C]
    · intro i
      change eval₂Hom hφ hx (rename e (MvPolynomial.X i : MvPolynomial σ R)) =
        eval₂Hom hφ hx' (MvPolynomial.X i : MvPolynomial σ R)
      simp only [MvPolynomial.coe_X, rename_X, coe_eval₂Hom, eval₂_X, Function.comp_apply]
  have h := MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries.equalizer cL cE
    (funext fun p => DFunLike.congr_fun hpoly p)
  have hEq := congrFun h f
  change eval₂Hom hφ hx (renameEquiv R e f) = eval₂Hom hφ hx' f at hEq
  simpa only [coe_eval₂Hom] using hEq

#print axioms eval₂_renameEquiv433

end LiftingCharZero.PadicFixedDeterminant
