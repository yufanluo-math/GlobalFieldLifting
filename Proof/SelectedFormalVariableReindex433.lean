module

public import ReducedFormalJacobian433
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Logic.Equiv.Set

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {σ τ J R : Type*} [CommRing R]

private theorem domCongr_eq_embDomain433 (e : σ ≃ τ) (d : σ →₀ ℕ) :
    Finsupp.domCongr e d = Finsupp.embDomain e.toEmbedding d :=
  (Finsupp.equivMapDomain_eq_mapDomain e d).trans (Finsupp.embDomain_eq_mapDomain e.toEmbedding d).symm

theorem coeff_renameEquiv_domCongr433 (e : σ ≃ τ) (d : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    coeff (Finsupp.domCongr e d) (renameEquiv R e f) = coeff d f := by
  rw [domCongr_eq_embDomain433]
  exact coeff_embDomain_rename e.toEmbedding f d

/-- Transport an actual formal partial derivative under a permutation
or reindexing of the variables. -/
theorem renameEquiv_pderiv433 (e : σ ≃ τ) (i : σ) (f : MvPowerSeries σ R) :
    renameEquiv R e (pderiv (R := R) i f) = pderiv (R := R) (e i) (renameEquiv R e f) := by
  apply MvPowerSeries.ext
  intro m
  obtain ⟨d, rfl⟩ := (Finsupp.domCongr e).surjective m
  have hsingle : Finsupp.domCongr e (Finsupp.single i (1 : ℕ)) = Finsupp.single (e i) 1 := by
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  have happ : (Finsupp.domCongr e d) (e i) = d i := by
    rw [domCongr_eq_embDomain433]
    change Finsupp.embDomain e.toEmbedding d (e.toEmbedding i) = d i
    exact Finsupp.embDomain_apply_self e.toEmbedding d i
  rw [coeff_renameEquiv_domCongr433, coeff_pderiv, coeff_pderiv,
    ← hsingle, ← map_add, coeff_renameEquiv_domCongr433, happ]

/-- Decompose the variable indices into the selected columns and their
actual complement. -/
def selectedColumnsEquiv433 (c : J ↪ σ) : (J ⊕ {i : σ // i ∉ Set.range c}) ≃ σ := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective c c.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range c))

@[simp] theorem selectedColumnsEquiv433_inl (c : J ↪ σ) (j : J) :
    selectedColumnsEquiv433 c (Sum.inl j) = c j := rfl

variable [Fintype J] [DecidableEq J]

/-- The original selected Jacobian minor becomes the first-column minor
in the actual active/free coordinates used in the Hensel theorem. -/
theorem rename_selectedJacobianMinor_to_active_columns433
    (c : J ↪ σ) (F : J → MvPowerSeries σ R) :
    let E := selectedColumnsEquiv433 c
    renameEquiv R E.symm (LiftingCharZero.FormalArc.selectedJacobianMinor c F) =
      LiftingCharZero.FormalArc.selectedJacobianMinor Sum.inl
        (fun j => renameEquiv R E.symm (F j)) := by
  let E := selectedColumnsEquiv433 c
  let b := (renameEquiv R E.symm).toRingHom
  change b (LiftingCharZero.FormalArc.selectedJacobianMinor c F) = _
  unfold LiftingCharZero.FormalArc.selectedJacobianMinor
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  change renameEquiv R E.symm (pderiv (R := R) (c i) (F j)) =
    pderiv (R := R) (Sum.inl i) (renameEquiv R E.symm (F j))
  rw [renameEquiv_pderiv433]
  have hi : E.symm (c i) = Sum.inl i := E.symm_apply_eq.mpr (selectedColumnsEquiv433_inl c i).symm
  rw [hi]

#print axioms coeff_renameEquiv_domCongr433
#print axioms renameEquiv_pderiv433
#print axioms selectedColumnsEquiv433_inl
#print axioms rename_selectedJacobianMinor_to_active_columns433

end LiftingCharZero.PadicFixedDeterminant
