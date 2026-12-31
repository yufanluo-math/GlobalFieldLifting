module

public import TheOriginalDyadicRealInvolutionUsesTheLiftedBlockCoordinates433
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic.Group

@[expose] public section


noncomputable section
namespace LiftingAudit.NumberField

open IsLocalRing Matrix Module
open scoped MatrixGroups

set_option Elab.async false
set_option maxHeartbeats 600000

/-- Lift the original real matrix in its original coordinates. The two
inequalities are precisely the manuscript's interval `[m,n-m]`, where
`m` is the rank of the actual residual involution minus the identity. -/
theorem theOriginalDyadicResidualInvolutionLiftsWithEachAllowedDeterminant433
    {O I : Type*} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) 2]
    [Fintype I] [DecidableEq I]
    (A : GL I (ResidueField O)) (sq : A * A = 1) (b : ℕ) :
    let f := Matrix.toLin' A.val
    let m := finrank (ResidueField O) (LinearMap.range (f - LinearMap.id))
    m ≤ b → b ≤ Fintype.card I - m →
      ∃ B : GL I O, B * B = 1 ∧ GeneralLinearGroup.map (residue O) B = A ∧
        B.val.det = (-1 : O) ^ b := by
  classical
  intro f m lower upper
  let k := ResidueField O
  have matSquare : A.val * A.val = 1 := congrArg Units.val sq
  have linearSquare (x : I → k) : f (f x) = x := by
    change A.val *ᵥ (A.val *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, matSquare, Matrix.one_mulVec]
  obtain ⟨p, u, v, basis, _, exponent, matrix⟩ :=
    theOriginalDyadicRealInvolutionUsesTheLiftedBlockCoordinates433 f linearSquare b lower
      (by simpa only [Module.finrank_fintype_fun_eq_card] using upper)
  obtain ⟨D, dsq, ddet, dred⟩ :=
    originalDyadicRealJordanBlocksLiftWithEachAllowedDeterminant433 (residue O) p u v
  let J := Σ j : Fin p ⊕ (Fin u ⊕ Fin v), dyadicRealBlockCoordinate433 j
  have card : Fintype.card J = Fintype.card I := by
    rw [← Module.finrank_eq_card_basis basis, Module.finrank_fintype_fun_eq_card]
  let idx := Fintype.equivOfCardEq card
  let basisI := basis.reindex idx
  let standard := Pi.basisFun k I
  let reindex := (Matrix.reindexAlgEquiv O O idx).toMonoidHom
  let D' : GL I O := Units.map reindex D
  have dsq' : D' * D' = 1 := by
    change Units.map reindex D * Units.map reindex D = 1
    rw [← map_mul, dsq, map_one]
  have ddet' : D'.val.det = (-1 : O) ^ b := by
    change (Matrix.reindexAlgEquiv O O idx D.val).det = _
    rw [Matrix.det_reindexAlgEquiv, ddet, exponent]
  have redD' : (GeneralLinearGroup.map (residue O) D').val =
      LinearMap.toMatrix basisI basisI f := by
    ext i j
    change (GeneralLinearGroup.map (residue O) D).val (idx.symm i) (idx.symm j) = _
    have reads := congrArg (fun M : Matrix J J k => M (idx.symm i) (idx.symm j))
      (dred.trans matrix.symm)
    calc
      _ = (LinearMap.toMatrix basis basis f) (idx.symm i) (idx.symm j) := reads
      _ = _ := by
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        change basis.repr (f (basis (idx.symm j))) (idx.symm i) =
          (basis.reindex idx).repr (f ((basis.reindex idx) j)) i
        rw [Basis.reindex_apply, Basis.repr_reindex_apply]
  let F := LinearMap.toMatrix basisI standard LinearMap.id
  let G := LinearMap.toMatrix standard basisI LinearMap.id
  have FG : F * G = 1 := by
    simpa only [F, G, LinearMap.id_comp, LinearMap.toMatrix_id]
      using (LinearMap.toMatrix_comp standard basisI standard LinearMap.id LinearMap.id).symm
  have GF : G * F = 1 := by
    simpa only [F, G, LinearMap.id_comp, LinearMap.toMatrix_id]
      using (LinearMap.toMatrix_comp basisI standard basisI LinearMap.id LinearMap.id).symm
  let C₀ : GL I k := ⟨F, G, FG, GF⟩
  have intertwined : A * C₀ = C₀ * GeneralLinearGroup.map (residue O) D' := by
    apply Units.ext
    change A.val * F = F * (GeneralLinearGroup.map (residue O) D').val
    have original : LinearMap.toMatrix standard standard f = A.val :=
      LinearMap.toMatrix'_toLin' A.val
    rw [redD', ← original]
    change LinearMap.toMatrix standard standard f * LinearMap.toMatrix basisI standard LinearMap.id =
      LinearMap.toMatrix basisI standard LinearMap.id * LinearMap.toMatrix basisI basisI f
    rw [← LinearMap.toMatrix_comp basisI standard standard,
      ← LinearMap.toMatrix_comp basisI basisI standard, LinearMap.comp_id, LinearMap.id_comp]
  choose entries reads using fun i j => residue_surjective (C₀.val i j)
  let frameMatrix : Matrix I I O := Matrix.of entries
  have redFrame : (residue O).mapMatrix frameMatrix = C₀.val := Matrix.ext reads
  have detFrame : IsUnit frameMatrix.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [(residue O).map_det, redFrame]
    exact (GeneralLinearGroup.det C₀).ne_zero
  let C : GL I O := GeneralLinearGroup.mk'' frameMatrix detFrame
  have redC : GeneralLinearGroup.map (residue O) C = C₀ := Units.ext redFrame
  let B : GL I O := C * D' * C⁻¹
  refine ⟨B, ?_, ?_, ?_⟩
  · change (C * D' * C⁻¹) * (C * D' * C⁻¹) = 1
    calc
      (C * D' * C⁻¹) * (C * D' * C⁻¹) = C * (D' * D') * C⁻¹ := by group
      _ = 1 := by rw [dsq', mul_one, mul_inv_cancel]
  · change GeneralLinearGroup.map (residue O) (C * D' * C⁻¹) = A
    rw [map_mul, map_mul, map_inv, redC, ← intertwined, mul_assoc, mul_inv_cancel, mul_one]
  · have det : GeneralLinearGroup.det B = GeneralLinearGroup.det D' := by
      change GeneralLinearGroup.det (C * D' * C⁻¹) = _
      rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det C) (GeneralLinearGroup.det D'),
        mul_assoc, mul_inv_cancel, mul_one]
    exact (congrArg Units.val det).trans ddet'

#print axioms theOriginalDyadicResidualInvolutionLiftsWithEachAllowedDeterminant433

end LiftingAudit.NumberField
end
