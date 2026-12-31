module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 425000

namespace LiftingCharZero.CHT

open Matrix
open scoped Kronecker MatrixGroups

variable {R I J G : Type*} [CommRing R] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Group G]

/-- Tensor two actual integral matrix units in the product frame. -/
def tensorUnit (A : GL I R) (B : GL J R) : GL (I × J) R where
  val := A.val ⊗ₖ B.val
  inv := A.inv ⊗ₖ B.inv
  val_inv := by rw [← mul_kronecker_mul, A.val_inv, B.val_inv, one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul, A.inv_val, B.inv_val, one_kronecker_one]

/-- The actual stabilizer action on a constituent and a multiplicity
module in their product frame. -/
def tensorStabilizerBlock (ρ : G →* GL I R) (μ : G →* GL J R) : G →* GL (I × J) R where
  toFun g := tensorUnit (ρ g) (μ g)
  map_one' := by
    apply Units.ext
    change (ρ 1).val ⊗ₖ (μ 1).val = 1
    rw [map_one, map_one]
    exact one_kronecker_one
  map_mul' g h := by
    apply Units.ext
    change (ρ (g * h)).val ⊗ₖ (μ (g * h)).val =
      ((ρ g).val ⊗ₖ (μ g).val) * ((ρ h).val ⊗ₖ (μ h).val)
    rw [map_mul, map_mul]
    exact mul_kronecker_mul _ _ _ _

/-- Exact determinant of the original tensor action, with both genuine
dimensions as exponents. -/
theorem tensorStabilizerBlock_det (ρ : G →* GL I R) (μ : G →* GL J R) (g : G) :
    GeneralLinearGroup.det (tensorStabilizerBlock ρ μ g) =
      GeneralLinearGroup.det (ρ g) ^ Fintype.card J * GeneralLinearGroup.det (μ g) ^ Fintype.card I := by
  apply Units.ext
  exact det_kronecker (ρ g).val (μ g).val

/-- Actual residue reduction commutes with the original tensor action. -/
theorem tensorStabilizerBlock_map {S : Type*} [CommRing S] (f : R →+* S)
    (ρ : G →* GL I R) (μ : G →* GL J R) :
    (GeneralLinearGroup.map f).comp (tensorStabilizerBlock ρ μ) =
      tensorStabilizerBlock ((GeneralLinearGroup.map f).comp ρ) ((GeneralLinearGroup.map f).comp μ) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  ext a b
  change f ((ρ g).val a.1 b.1 * (μ g).val a.2 b.2) = f ((ρ g).val a.1 b.1) * f ((μ g).val a.2 b.2)
  exact map_mul f _ _

/-- In the natural matrix-unit topology, the tensor action is continuous
in both original factors. -/
theorem continuous_tensorStabilizerBlock [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
    (ρ : G →* GL I R) (μ : G →* GL J R) (cρ : Continuous ρ) (cμ : Continuous μ) :
    Continuous (tensorStabilizerBlock ρ μ) := by
  have h (A : G → Matrix I I R) (B : G → Matrix J J R)
      (cA : Continuous A) (cB : Continuous B) : Continuous (fun g => A g ⊗ₖ B g) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp cA)).mul
      ((continuous_apply j.2).comp ((continuous_apply i.2).comp cB))
  apply Units.continuous_iff.mpr
  exact ⟨h _ _ (Units.continuous_val.comp cρ) (Units.continuous_val.comp cμ),
    h _ _ (Units.continuous_coe_inv.comp cρ) (Units.continuous_coe_inv.comp cμ)⟩

#print axioms tensorStabilizerBlock_det
#print axioms tensorStabilizerBlock_map
#print axioms continuous_tensorStabilizerBlock

end LiftingCharZero.CHT
