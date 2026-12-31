module

public import ReducedFormalJacobian433
public import Mathlib

@[expose] public section


noncomputable section

namespace LiftingCharZero.FormalArc

open MvPowerSeries

set_option maxHeartbeats 2100000

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq J]

/-- A full-row-rank matrix over a field has a nonsingular minor using all its
rows and some distinct columns. -/
private theorem exists_full_row_minor (M : Matrix J I K)
    (hM : LinearIndependent K (fun j => M j)) :
    ∃ c : J ↪ I, (M.submatrix id c).det ≠ 0 := by
  classical
  let col (i : I) : J → K := fun j => M j i
  have hs : Submodule.span K (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hspan⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hfx (x : J → K) : f x = ∑ j, x j * f (Pi.single j 1) := by
      conv_lhs => rw [← (Pi.basisFun K J).sum_repr x]
      simp [map_sum, smul_eq_mul]
    have hsum : ∑ j, f (Pi.single j 1) • M j = 0 := by
      funext i
      have hi : col i ∈ LinearMap.ker f := hspan (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.mem_ker, hfx] at hi
      simpa [col, Finset.sum_apply, mul_comm] using hi
    have hzero (j : J) : f (Pi.single j 1) = 0 :=
      Fintype.linearIndependent_iff.mp hM _ hsum j
    apply hf
    apply (Pi.basisFun K J).ext
    intro j
    simpa using hzero j
  obtain ⟨C, c, hc, hsp, hli⟩ := exists_linearIndependent' K col
  have hsp' : Submodule.span K (Set.range (col ∘ c)) = ⊤ := hsp.trans hs
  let : Finite C := Finite.of_injective c hc
  let : Fintype C := Fintype.ofFinite C
  let b := Module.Basis.mk hli hsp'.ge
  have hcard : Fintype.card C = Fintype.card J := by
    simpa using (Module.finrank_eq_card_basis b).symm
  let e : J ≃ C := Fintype.equivOfCardEq hcard.symm
  let g : J ↪ I := ⟨c ∘ e, hc.comp e.injective⟩
  refine ⟨g, ?_⟩
  have hli' : LinearIndependent K (Matrix.row (M.submatrix id g).transpose) :=
    hli.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_transpose, isUnit_iff_ne_zero] at hli'
  exact hli'

/-- Full row rank of the actual formal Jacobian over the fraction field of
the prime quotient supplies a selected nonzero minor of the original equations. -/
theorem exists_selectedJacobianMinor_not_mem_of_generic_row_rank
    {k σ J : Type} [Field k] [Fintype σ] [Fintype J] [DecidableEq J]
    (F : J → MvPowerSeries σ k) (P : Ideal (MvPowerSeries σ k)) [P.IsPrime]
    (full : LinearIndependent (FractionRing (MvPowerSeries σ k ⧸ P))
      (fun j i => algebraMap (MvPowerSeries σ k ⧸ P)
        (FractionRing (MvPowerSeries σ k ⧸ P)) (Ideal.Quotient.mk P (pderiv (R := k) i (F j))))) :
    ∃ columns : J ↪ σ, selectedJacobianMinor columns F ∉ P := by
  let A := MvPowerSeries σ k ⧸ P
  let q := (algebraMap A (FractionRing A)).comp (Ideal.Quotient.mk P)
  let M : Matrix J σ (FractionRing A) := Matrix.of fun j i => q (pderiv (R := k) i (F j))
  obtain ⟨columns, hminor⟩ := exists_full_row_minor M full
  refine ⟨columns, fun h => hminor ?_⟩
  have hh : q (selectedJacobianMinor columns F) = 0 := by
    change algebraMap A (FractionRing A) (Ideal.Quotient.mk P _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
  unfold selectedJacobianMinor at hh
  rw [RingHom.map_det] at hh
  exact hh

#print axioms exists_selectedJacobianMinor_not_mem_of_generic_row_rank

end LiftingCharZero.FormalArc
