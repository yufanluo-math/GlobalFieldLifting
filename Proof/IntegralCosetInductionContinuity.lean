module

public import IntegralCosetMatrixInduction
public import ContinuousFiniteCosetInduction
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units

@[expose] public section


noncomputable section
set_option maxHeartbeats 2300000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {R G I : Type*} [CommRing R] [Group G] [Fintype I] [DecidableEq I]
variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Actual matrix induction from an open subgroup, with the natural
matrix unit topology on both coefficient groups, is continuous. -/
theorem induceActualCosetMatrix_continuous (H : Subgroup G) (hH : IsOpen (H : Set G))
    [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)]
    (ρ : H →* GL I R) (cρ : Continuous ρ) :
    Continuous (induceMatrixInCosetFrame (actualInductionCosetFrame H) ρ) := by
  let frame := actualInductionCosetFrame H
  let f := induceMatrixInCosetFrame frame ρ
  letI : DiscreteTopology (G ⧸ H) := discrete_actual_left_cosets H hH
  have cMat : Continuous (fun g => (f g).val) := by
    apply continuous_pi
    rintro ⟨i, j⟩
    apply continuous_pi
    rintro ⟨m, l⟩
    let pos (g : G) : G ⧸ H := (frame.perm g)⁻¹ j
    have cp : Continuous pos := continuous_inv.smul continuous_const
    let b (g : G) : H := inductionCosetBlock frame g (pos g)
    have cRep : Continuous frame.representatives := continuous_of_discreteTopology
    have cRaw : Continuous (fun g : G => (frame.representatives j)⁻¹*(g*frame.representatives (pos g))) :=
      continuous_const.mul (continuous_id.mul (cRep.comp cp))
    have he (g : G) : (frame.representatives j)⁻¹*(g*frame.representatives (pos g)) = (b g).val := by
      change _ = (frame.representatives (frame.perm g (pos g)))⁻¹ * (g * frame.representatives (pos g))
      rw [show frame.perm g (pos g) = j from (frame.perm g).apply_symm_apply j]
    have cb : Continuous b := Topology.IsInducing.subtypeVal.continuous_iff.mpr (cRaw.congr he)
    have cVal : Continuous (fun A : GL I R => (A.val : Matrix I I R)) := Units.continuous_val
    have cRow : Continuous (fun A : Matrix I I R => A i) := continuous_apply i
    have cCol : Continuous (fun r : I → R => r m) := continuous_apply m
    have cA : Continuous (fun g => (ρ (b g)).val i m) :=
      cCol.comp (cRow.comp (cVal.comp (cρ.comp cb)))
    have hopen : IsOpen {g | pos g = l} := (isOpen_discrete ({l} : Set (G ⧸ H))).preimage cp
    have hclosed : IsClosed {g | pos g = l} := (isClosed_discrete ({l} : Set (G ⧸ H))).preimage cp
    have cPiece : Continuous (fun g => if pos g = l then (ρ (b g)).val i m else 0) := by
      apply Continuous.if _ cA continuous_const
      rw [hclosed.frontier_eq, hopen.interior_eq, Set.sdiff_self]
      intro a ha
      exact ha.elim
    refine cPiece.congr fun g => ?_
    change _ = (induceMatrixInCosetFrame frame ρ g).val (i, j) (m, l)
    rw [induceMatrixInCosetFrame_val, permutedBlockMatrix, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    rfl
  apply Units.continuous_iff.mpr
  refine ⟨cMat, ?_⟩
  exact (cMat.comp continuous_inv).congr (fun g => congrArg Units.val (map_inv f g))

#print axioms induceActualCosetMatrix_continuous

end LiftingCharZero.CHT
