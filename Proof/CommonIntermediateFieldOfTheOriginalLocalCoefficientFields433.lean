module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


noncomputable section
namespace LiftingCharZero.CHT
open Matrix
open scoped MatrixGroups
set_option Elab.async false
set_option maxHeartbeats 90000

/-- In the given ambient field, the compositum of the finitely many original
local coefficient fields is finite. Its canonical embeddings recover all the
original embeddings into the ambient field. -/
theorem oneFiniteOriginalIntermediateFieldContainsAllLocalCoefficientFields433
    {k L J : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [Finite J]
    (E : J → IntermediateField k L) [∀ j, Finite (E j)] :
    ∃ (C : IntermediateField k L) (contains : ∀ j, E j ≤ C),
      Finite C ∧ C = (⨆ j, E j) ∧
        ∀ j, C.subtype.comp (IntermediateField.inclusion (contains j)) = (E j).subtype := by
  let : ∀ j, FiniteDimensional k (E j) := fun _ => Module.Finite.of_finite
  let C : IntermediateField k L := iSup E
  let : FiniteDimensional k C := by
    change FiniteDimensional k (↥(iSup E : IntermediateField k L))
    infer_instance
  let basis := Module.finBasis k C
  have fin : Finite C := Finite.of_injective basis.equivFun basis.equivFun.injective
  refine ⟨C, le_iSup E, fin, rfl, fun j => ?_⟩
  ext x
  rfl

/-- Transporting a matrix to the common intermediate field and then into
the ambient field reads the identical original matrix. The statement is an
equality of the actual general linear group maps and applies to every frame
and every block homomorphism without reindexing their matrices. -/
theorem inclusionBetweenOriginalCoefficientFieldsKeepsTheSameGLMatrix433
    {k L I : Type*} [Field k] [Field L] [Algebra k L] [Fintype I] [DecidableEq I]
    {E C : IntermediateField k L} (contains : E ≤ C) :
    (GeneralLinearGroup.map (n := I) C.subtype).comp
      (GeneralLinearGroup.map (IntermediateField.inclusion contains).toRingHom) =
      GeneralLinearGroup.map E.subtype := rfl

#print axioms oneFiniteOriginalIntermediateFieldContainsAllLocalCoefficientFields433
#print axioms inclusionBetweenOriginalCoefficientFieldsKeepsTheSameGLMatrix433
end LiftingCharZero.CHT
end
