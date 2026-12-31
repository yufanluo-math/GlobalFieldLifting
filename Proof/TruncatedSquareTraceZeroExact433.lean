module

public import TruncatedSquareTraceZeroAdjoint433
public import Mathlib.Algebra.Exact.Basic

@[expose] public section


/-! The two coefficients of a trace-zero matrix modulo t² give the
additive coordinates of the primal jet and its short exact sequence. -/

noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option autoImplicit false
set_option Elab.async false

variable (k I : Type*) [Field k] [Fintype I]

local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "sl₂" => LinearMap.ker (Matrix.traceLinearMap I (Square k) (Square k))
local notation "jet" => matrixOfSquareCoefficients k I
local notation "coeff₀" => AddMonoidHom.mapMatrix (squareCoeff k 0)
local notation "coeff₁" => AddMonoidHom.mapMatrix (squareCoeff k 1)

def squareTraceZeroCoordinateEquiv433 : sl₂ ≃+ sl × sl where
  toFun Z :=
    let h := (squareMatrix_trace_zero_iff_coefficients_trace_zero433 k I Z.val).mp Z.property
    (⟨coeff₀ Z.val, h.1⟩, ⟨coeff₁ Z.val, h.2⟩)
  invFun x := ⟨jet x.1.val x.2.val, by
    apply (squareMatrix_trace_zero_iff_coefficients_trace_zero433 k I _).mpr
    rw [mapSquareCoeff_zero_matrixOf, mapSquareCoeff_one_matrixOf]
    exact ⟨x.1.property, x.2.property⟩⟩
  left_inv Z := by
    apply Subtype.ext
    apply squareMatrixCoefficients_ext k I
    · exact mapSquareCoeff_zero_matrixOf k I (coeff₀ Z.val) (coeff₁ Z.val)
    · exact mapSquareCoeff_one_matrixOf k I (coeff₀ Z.val) (coeff₁ Z.val)
  right_inv x := by
    apply Prod.ext
    · exact Subtype.ext (mapSquareCoeff_zero_matrixOf k I x.1.val x.2.val)
    · exact Subtype.ext (mapSquareCoeff_one_matrixOf k I x.1.val x.2.val)
  map_add' X Y := by
    apply Prod.ext
    · exact Subtype.ext (map_add coeff₀ X.val Y.val)
    · exact Subtype.ext (map_add coeff₁ X.val Y.val)

local notation "coords" => squareTraceZeroCoordinateEquiv433 k I

def squareTraceZeroInclusion433 : sl →+ sl₂ :=
  (coords).symm.toAddMonoidHom.comp (AddMonoidHom.inr sl sl)

def squareTraceZeroProjection433 : sl₂ →+ sl :=
  (AddMonoidHom.fst sl sl).comp (coords).toAddMonoidHom

local notation "incl" => squareTraceZeroInclusion433 k I
local notation "proj" => squareTraceZeroProjection433 k I

theorem squareTraceZeroInclusion_val433 (x : sl) :
    (incl x).val = jet 0 x.val := rfl

theorem squareTraceZeroProjection_val433 (Z : sl₂) :
    (proj Z).val = coeff₀ Z.val := rfl

theorem squareTraceZeroInclusion_coordinates433 (x : sl) :
    coords (incl x) = (0, x) := (coords).apply_symm_apply (0, x)

theorem squareTraceZeroShortExact433 :
    Function.Injective incl ∧ Function.Exact incl proj ∧ Function.Surjective proj := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have hc := congrArg (fun Z => (coords Z).2) h
    simpa only [squareTraceZeroInclusion_coordinates433] using hc
  · intro Z
    change (coords Z).1 = 0 ↔ Z ∈ Set.range incl
    constructor
    · intro h
      refine ⟨(coords Z).2, (coords).injective ?_⟩
      rw [squareTraceZeroInclusion_coordinates433]
      exact Prod.ext h.symm rfl
    · rintro ⟨x, rfl⟩
      rw [squareTraceZeroInclusion_coordinates433]
  · intro x
    refine ⟨(coords).symm (x, 0), ?_⟩
    change (coords ((coords).symm (x, 0))).1 = x
    rw [AddEquiv.apply_symm_apply]

#print axioms squareTraceZeroCoordinateEquiv433
#print axioms squareTraceZeroInclusion_val433
#print axioms squareTraceZeroProjection_val433
#print axioms squareTraceZeroShortExact433

end TruncatedPolynomialCube433
