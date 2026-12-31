module

public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Abel

@[expose] public section


noncomputable section
namespace LiftingAudit
open Module
set_option Elab.async false

/-- The two eigenspaces of the original involution supply an actual basis
with eigenvalues one and minus one in the original residual field. -/
theorem everyOddResidualInvolutionHasABasisOfOriginalSignLines433
    {k I : Type*} [Field k] [Fintype I] (two : (2 : k) ≠ 0)
    (f : Module.End k (I → k)) (sq : ∀ v, f (f v) = v) :
    ∃ (basis : Basis I k (I → k)) (positive : I → Bool),
      ∀ i, f (basis i) = (if positive i then (1 : k) else -1) • basis i := by
  classical
  let P := f.eigenspace 1
  let Q := f.eigenspace (-1)
  have disj : Disjoint P Q := by
    rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨hp, hq⟩ := Submodule.mem_inf.mp hx
    have plus : f x = x := by simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp hp
    have minus : f x = -x := by simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hq
    have sumZero : x + x = 0 := (congrArg (x + ·) (plus.symm.trans minus)).trans (add_neg_cancel x)
    have scalarZero : (2 : k) • x = 0 := by rwa [two_smul]
    exact (Submodule.mem_bot k).mpr ((smul_eq_zero.mp scalarZero).resolve_left two)
  have codisj : Codisjoint P Q := by
    rw [codisjoint_iff_le_sup]
    intro x _
    let a : k := (2 : k)⁻¹
    have p : a • (x + f x) ∈ P := by
      apply P.smul_mem
      refine Module.End.mem_eigenspace_iff.mpr ?_
      rw [map_add, sq, one_smul, add_comm]
    have q : a • (x - f x) ∈ Q := by
      apply Q.smul_mem
      refine Module.End.mem_eigenspace_iff.mpr ?_
      rw [map_sub, sq, neg_one_smul, neg_sub]
    refine Submodule.mem_sup.mpr ⟨_, p, _, q, ?_⟩
    calc
      a • (x + f x) + a • (x - f x) = a • ((x + f x) + (x - f x)) := (smul_add _ _ _).symm
      _ = a • (x + x) := by congr 1; abel
      _ = x := by rw [← two_smul k x, smul_smul, inv_mul_cancel₀ two, one_smul]
  let e := P.prodEquivOfIsCompl Q ⟨disj, codisj⟩
  let bP := Module.finBasis k P
  let bQ := Module.finBasis k Q
  let b := (bP.prod bQ).map e
  have cardEq : Fintype.card (Fin (finrank k P) ⊕ Fin (finrank k Q)) = Fintype.card I := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  let idx := Fintype.equivOfCardEq cardEq
  let sign : Fin (finrank k P) ⊕ Fin (finrank k Q) → Bool := Sum.elim (fun _ => true) (fun _ => false)
  refine ⟨b.reindex idx, sign ∘ idx.symm, ?_⟩
  intro i
  obtain ⟨j, rfl⟩ := idx.surjective i
  change f (b.reindex idx (idx j)) = (if sign (idx.symm (idx j)) then (1 : k) else -1) • _
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  change f (b j) = (if sign j then (1 : k) else -1) • b j
  rcases j with j | j
  · have v : b (Sum.inl j) = (bP j : I → k) := by
      rw [Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
      simp
    rw [v]
    exact Module.End.mem_eigenspace_iff.mp (bP j).property
  · have v : b (Sum.inr j) = (bQ j : I → k) := by
      rw [Basis.map_apply, Submodule.coe_prodEquivOfIsCompl', Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
      simp
    rw [v]
    exact Module.End.mem_eigenspace_iff.mp (bQ j).property

#print axioms everyOddResidualInvolutionHasABasisOfOriginalSignLines433
end LiftingAudit
