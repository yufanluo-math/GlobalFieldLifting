module

public import ActualSpecialFibreJacobian433
public import EvalFormalVariableReindex433

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries RingTheory.Sequence LiftingCharZero.FormalArc

set_option maxHeartbeats 4500000

/-- The actual arc evaluation over discrete coefficient fields commutes
with reindexing the variables. -/
theorem evalAlongArc_renameEquiv433 {k l σ τ : Type*} [Field k] [Field l] [Finite σ] [Finite τ]
    (e : σ ≃ τ) (ι : k →+* l) (x : τ → PowerSeries l)
    (hx : ∀ j, PowerSeries.constantCoeff (x j) = 0) (g : MvPowerSeries σ k) :
    evalAlongArc ι x (renameEquiv k e g) = evalAlongArc ι (x ∘ e) g := by
  let : UniformSpace k := ⊥
  let : UniformSpace l := ⊥
  let : DiscreteUniformity k := ⟨rfl⟩
  let : DiscreteUniformity l := ⟨rfl⟩
  have hc : Continuous (PowerSeries.C.comp ι) :=
    PowerSeries.WithPiTopology.continuous_C.comp (continuous_of_discreteTopology : Continuous ι)
  have hEval : HasEval x := by
    refine ⟨fun j => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hx j), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  exact eval₂_renameEquiv433 e (PowerSeries.C.comp ι) hc x hEval g

/-- In the regular special-fibre presentation, the transverse arc can be
written directly in the active/free coordinates of the Hensel correction.
The arc still solves the reductions of the same original equations and
survives the same actual formal minor. -/
theorem exists_transverse_arc_in_selected_coordinates433
    {p : ℕ} [Fact p.Prime] {k σ R : Type} [Field k] [Finite k] [CharP k p]
    [Fintype σ] [CommRing R] {r : ℕ}
    {B : Type*} [CommRing B] [IsDomain B]
    (red : R →+* k) (q : MvPowerSeries σ k →+* B) (F : Fin r → MvPowerSeries σ R)
    (hker : RingHom.ker q = Ideal.span (Set.range fun j => MvPowerSeries.map red (F j)))
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn fun j => MvPowerSeries.map red (F j)))
    (hw : FormalGenericJacobianCriterion433 k) :
    ∃ (columns : Fin r ↪ σ) (l : Type) (_ : Field l) (_ : Finite l)
      (ι : k →+* l) (x : (Fin r ⊕ {i : σ // i ∉ Set.range columns}) → PowerSeries l),
      let G (j : Fin r) := renameEquiv R (selectedColumnsEquiv433 columns).symm (F j)
      (∀ i, PowerSeries.constantCoeff (x i) = 0) ∧
      (∀ j, evalAlongArc ι x (MvPowerSeries.map red (G j)) = 0) ∧
      evalAlongArc ι x (MvPowerSeries.map red (selectedJacobianMinor Sum.inl G)) ≠ 0 := by
  classical
  obtain ⟨columns, l, hl, hfin, ι, x, hx, heq, hΔ⟩ :=
    exists_transverse_arc_of_presented_special_fibre433 red q F hker hreg hw
  let : Field l := hl
  let E := selectedColumnsEquiv433 columns
  let y := x ∘ E
  let G (j : Fin r) := renameEquiv R E.symm (F j)
  have hy : ∀ j, PowerSeries.constantCoeff (y j) = 0 := fun j => hx (E j)
  have hyx : y ∘ E.symm = x := by
    funext j
    simp [y, Function.comp_apply]
  have hmap (g : MvPowerSeries σ R) :
      MvPowerSeries.map red (renameEquiv R E.symm g) = renameEquiv k E.symm (MvPowerSeries.map red g) :=
    (MvPowerSeries.rename_map E.symm red g).symm
  have hminor : selectedJacobianMinor Sum.inl G =
      renameEquiv R E.symm (selectedJacobianMinor columns F) :=
    (rename_selectedJacobianMinor_to_active_columns433 columns F).symm
  refine ⟨columns, l, hl, hfin, ι, y, hy, fun j => ?_, ?_⟩
  · change evalAlongArc ι y (MvPowerSeries.map red (G j)) = 0
    change evalAlongArc ι y (MvPowerSeries.map red (renameEquiv R E.symm (F j))) = 0
    rw [hmap, evalAlongArc_renameEquiv433 E.symm ι y hy, hyx]
    exact heq j
  · change evalAlongArc ι y (MvPowerSeries.map red (selectedJacobianMinor Sum.inl G)) ≠ 0
    rw [hminor, hmap, evalAlongArc_renameEquiv433 E.symm ι y hy, hyx]
    exact hΔ

#print axioms evalAlongArc_renameEquiv433
#print axioms exists_transverse_arc_in_selected_coordinates433

end LiftingCharZero.PadicFixedDeterminant
