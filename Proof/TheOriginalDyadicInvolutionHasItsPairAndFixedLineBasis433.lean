module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Abel

@[expose] public section


noncomputable section
namespace LiftingAudit.NumberField

open Module

set_option Elab.async false
set_option maxHeartbeats 400000

/-- Use a complement of the original kernel and a complement of the
original range inside that kernel. The basis of the first complement is
the inverse image of the same range basis under the original endomorphism. -/
theorem originalSquareZeroEndomorphismHasPairedRangeBasis433
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (N : Module.End k V) (square : ∀ x, N (N x) = 0) :
    ∃ (m r : ℕ) (b : Basis ((Fin m ⊕ Fin r) ⊕ Fin m) k V),
      m = finrank k (LinearMap.range N) ∧ finrank k V = m + r + m ∧
      (∀ i, N (b (Sum.inl (Sum.inl i))) = 0) ∧
      (∀ j, N (b (Sum.inl (Sum.inr j))) = 0) ∧
      ∀ i, N (b (Sum.inr i)) = b (Sum.inl (Sum.inl i)) := by
  classical
  let K := LinearMap.ker N
  let R := LinearMap.range N
  have le : R ≤ K := by
    rintro y ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (square x)
  obtain ⟨C, complementC⟩ := Submodule.exists_isCompl K
  let RK := R.comap K.subtype
  obtain ⟨W, complementW⟩ := Submodule.exists_isCompl RK
  let eRC : R ≃ₗ[k] C :=
    N.quotKerEquivRange.symm.trans (K.quotientEquivOfIsCompl C complementC)
  have readsC (x : R) : N ((eRC x : C) : V) = (x : V) := by
    change (N.quotKerEquivRange (Submodule.Quotient.mk ((eRC x : C) : V)) : V) = (x : V)
    rw [show Submodule.Quotient.mk ((eRC x : C) : V) = N.quotKerEquivRange.symm x from
      Submodule.mk_quotientEquivOfIsCompl_apply complementC _,
      LinearEquiv.apply_symm_apply]
  let eRK : R ≃ₗ[k] RK := (Submodule.comapSubtypeEquivOfLe le).symm
  let bR := Module.finBasis k R
  let bW := Module.finBasis k W
  let bC := bR.map eRC
  let bK := ((bR.map eRK).prod bW).map (RK.prodEquivOfIsCompl W complementW)
  let b := (bK.prod bC).map (K.prodEquivOfIsCompl C complementC)
  have card : finrank k V = finrank k R + finrank k W + finrank k R := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_sum]
    simp only [Fintype.card_fin]
  have kernel (i : Fin (finrank k R) ⊕ Fin (finrank k W)) :
      b (Sum.inl i) = ((bK i : K) : V) := by
    change (K.prodEquivOfIsCompl C complementC) (bK.prod bC (Sum.inl i)) = _
    rw [Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
    simp
  have range (i : Fin (finrank k R)) :
      b (Sum.inl (Sum.inl i)) = (bR i : V) := by
    rw [kernel]
    change (((RK.prodEquivOfIsCompl W complementW) ((bR.map eRK).prod bW (Sum.inl i)) : K) : V) = _
    rw [Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
    simp only [Basis.map_apply, Submodule.coe_zero, add_zero]
    rfl
  have preimage (i : Fin (finrank k R)) :
      b (Sum.inr i) = ((eRC (bR i) : C) : V) := by
    change (K.prodEquivOfIsCompl C complementC) (bK.prod bC (Sum.inr i)) = _
    rw [Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
    simp [bC]
  refine ⟨_, _, b, rfl, card, ?_, ?_, ?_⟩
  · intro i
    rw [kernel]
    exact LinearMap.mem_ker.mp (bK (Sum.inl i)).property
  · intro i
    rw [kernel]
    exact LinearMap.mem_ker.mp (bK (Sum.inr i)).property
  · intro i
    rw [range, preimage]
    exact readsC (bR i)

/-- The original involution in characteristic two is a disjoint family of
size-two Jordan pairs and fixed lines, with the actual original range
dimension as the number of pairs. -/
theorem theOriginalDyadicInvolutionHasItsPairAndFixedLineBasis433
    {k V : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : Module.End k V) (sq : ∀ x, f (f x) = x) :
    ∃ (m r : ℕ) (b : Basis ((Fin m ⊕ Fin r) ⊕ Fin m) k V),
      m = finrank k (LinearMap.range (f - LinearMap.id)) ∧ finrank k V = m + r + m ∧
      (∀ i, f (b (Sum.inl (Sum.inl i))) = b (Sum.inl (Sum.inl i))) ∧
      (∀ j, f (b (Sum.inl (Sum.inr j))) = b (Sum.inl (Sum.inr j))) ∧
      ∀ i, f (b (Sum.inr i)) = b (Sum.inl (Sum.inl i)) + b (Sum.inr i) := by
  let N : Module.End k V := f - LinearMap.id
  have two : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have square (x : V) : N (N x) = 0 := by
    change f (f x - x) - (f x - x) = 0
    rw [map_sub, sq]
    calc
      x - f x - (f x - x) = x + x - (f x + f x) := by abel
      _ = 0 := by rw [← two_smul k x, ← two_smul k (f x), two, zero_smul, zero_smul, sub_self]
  obtain ⟨m, r, b, hm, card, range, fixed, preimage⟩ :=
    originalSquareZeroEndomorphismHasPairedRangeBasis433 N square
  have reads (x : V) : f x = N x + x := (sub_add_cancel (f x) x).symm
  refine ⟨m, r, b, hm, card, ?_, ?_, ?_⟩
  · intro i
    rw [reads, range, zero_add]
  · intro j
    rw [reads, fixed, zero_add]
  · intro i
    rw [reads, preimage]

#print axioms originalSquareZeroEndomorphismHasPairedRangeBasis433
#print axioms theOriginalDyadicInvolutionHasItsPairAndFixedLineBasis433

end LiftingAudit.NumberField
end
