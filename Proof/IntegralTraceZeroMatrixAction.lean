module

public import IntegralTraceZeroCoordinates
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


/-! The actual adjoint action in the omitted-entry coordinates, with
continuous matrix entries and naturality under scalar change. -/

noncomputable section

namespace LiftingAudit

open Matrix Topology

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
  (a : ι)

local notation "J" => traceZeroCoordinateIndex a
local notation "T" => principalTraceZero ι R
local notation "E" => integralTraceZeroCoordinateEquiv (R := R) a

def traceZeroLinearConjugation (U : GL ι R) : T ≃ₗ[R] T where
  __ := traceZeroConjugation U
  map_smul' r X := Subtype.ext (by
    change U.val * (r • X.val) * U⁻¹.val = r • (U.val * X.val * U⁻¹.val)
    rw [Matrix.mul_smul, Matrix.smul_mul])

def integralTraceZeroCoordinateAction : GL ι R →* Module.End R (J → R) where
  toFun U := (E).toLinearMap.comp ((traceZeroLinearConjugation U).toLinearMap.comp (E).symm.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    change E (traceZeroConjugation (1 : GL ι R) ((E).symm x)) = x
    calc
      _ = E ((E).symm x) := by
        apply congrArg E
        apply Subtype.ext
        change (1 : Matrix ι ι R) * ((E).symm x).val * 1 = ((E).symm x).val
        rw [one_mul, mul_one]
      _ = x := (E).apply_symm_apply x
  map_mul' U W := by
    apply LinearMap.ext
    intro x
    change E (traceZeroConjugation (U * W) ((E).symm x)) =
      E (traceZeroConjugation U ((E).symm (E (traceZeroConjugation W ((E).symm x)))))
    rw [(E).symm_apply_apply]
    apply congrArg E
    apply Subtype.ext
    change (U * W).val * ((E).symm x).val * (U * W)⁻¹.val =
      U.val * (W.val * ((E).symm x).val * W⁻¹.val) * U⁻¹.val
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

def integralTraceZeroMatrixAction : GL ι R →* GL J R :=
  (Units.map (LinearMap.toMatrixAlgEquiv' (R := R) (n := J)).toRingHom.toMonoidHom).comp
    (integralTraceZeroCoordinateAction a).toHomUnits

theorem integralTraceZeroMatrixAction_mulVec (U : GL ι R) (X : T) :
    (integralTraceZeroMatrixAction a U).val *ᵥ E X =
      E (traceZeroConjugation U X) := by
  change (Matrix.toLin' (LinearMap.toMatrix' (integralTraceZeroCoordinateAction a U))) (E X) = _
  rw [Matrix.toLin'_toMatrix']
  change E (traceZeroConjugation U ((E).symm (E X))) = _
  rw [(E).symm_apply_apply]

theorem integralTraceZeroMatrixAction_entry (U : GL ι R) (i j : J) :
    (integralTraceZeroMatrixAction a U).val i j =
      E (traceZeroConjugation U ((E).symm (Pi.single j 1))) i := by
  change LinearMap.toMatrix' (integralTraceZeroCoordinateAction a U) i j = _
  rw [LinearMap.toMatrix'_apply]
  rfl

private theorem traceZeroMap_conjugation (f : R →+* S) (U : GL ι R) (X : T) :
    traceZeroMap f (traceZeroConjugation U X) =
      traceZeroConjugation (GeneralLinearGroup.map f U) (traceZeroMap f X) := by
  apply Subtype.ext
  change f.mapMatrix (U.val * X.val * U⁻¹.val) =
    f.mapMatrix U.val * f.mapMatrix X.val * (GeneralLinearGroup.map f U)⁻¹.val
  rw [map_mul, map_mul, ← map_inv]
  rfl

theorem integralTraceZeroMatrixAction_map (f : R →+* S) (U : GL ι R) :
    GeneralLinearGroup.map f (integralTraceZeroMatrixAction a U) =
      integralTraceZeroMatrixAction a (GeneralLinearGroup.map f U) := by
  apply GeneralLinearGroup.ext
  intro i j
  change f ((integralTraceZeroMatrixAction a U).val i j) =
    (integralTraceZeroMatrixAction a (GeneralLinearGroup.map f U)).val i j
  rw [integralTraceZeroMatrixAction_entry, integralTraceZeroMatrixAction_entry,
    ← integralTraceZeroCoordinates_map, traceZeroMap_conjugation]
  have hv : traceZeroMap f ((E).symm (Pi.single j 1)) =
      (integralTraceZeroCoordinateEquiv (R := S) a).symm (Pi.single j 1) := by
    apply (integralTraceZeroCoordinateEquiv (R := S) a).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    rw [integralTraceZeroCoordinates_map, LinearEquiv.apply_symm_apply]
    by_cases hjk : k = j <;> simp [hjk]
  rw [hv]

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem integralTraceZeroMatrixAction_continuous :
    Continuous (integralTraceZeroMatrixAction (R := R) a) := by
  have hv : Continuous fun U : GL ι R => (integralTraceZeroMatrixAction a U).val := by
    apply continuous_matrix
    intro i j
    simp only [integralTraceZeroMatrixAction_entry]
    let X := (E).symm (Pi.single j 1)
    change Continuous fun U : GL ι R => (U.val * X.val * U⁻¹.val) i.val.1 i.val.2
    exact ((Units.continuous_val.mul continuous_const).mul Units.continuous_coe_inv).matrix_elem _ _
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  exact (hv.comp continuous_inv).congr fun U => congrArg Units.val (map_inv _ U)

#print axioms integralTraceZeroMatrixAction_mulVec
#print axioms integralTraceZeroMatrixAction_map
#print axioms integralTraceZeroMatrixAction_continuous

end LiftingAudit
