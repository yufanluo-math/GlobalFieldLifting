module

public import TruncatedSquareScalarAdjointCoordinates433

@[expose] public section


/-! The genuine first-congruence action fixes the first coordinate of the
square scalar quotient and fixes its entire bottom subgroup pointwise. -/
noncomputable section

namespace TruncatedPolynomialCube433

open LiftingAudit Matrix

set_option Elab.async false
set_option maxHeartbeats 740000

variable (k I : Type*) [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Mat₂" => Matrix I I (Square k)
local notation "Sc" => traceZeroScalarLine k I
local notation "D" => Mat ⧸ Sc
local notation "q" => Submodule.mkQ Sc
local notation "jet" => matrixOfSquareCoefficients k I
local notation "Q" => SquareMatrixModScalars k I
local notation "coords" => squareScalarCoordinateEquiv k I

def squareScalarTop433 : Q →+ D :=
  (AddMonoidHom.fst D D).comp (AddEquiv.toAddMonoidHom coords)

private theorem squareScalar_representative433 (x : Q) :
    ∃ A B : Mat, x = squareMatrixModScalarsMk k I (jet A B) := by
  obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k I) x
  let A := (squareCoeff k 0).mapMatrix Z
  let B := (squareCoeff k 1).mapMatrix Z
  have hAB : jet A B = Z := by
    apply squareMatrixCoefficients_ext k I
    · exact mapSquareCoeff_zero_matrixOf k I A B
    · exact mapSquareCoeff_one_matrixOf k I A B
  exact ⟨A, B, (congrArg (squareMatrixModScalarsMk k I) hAB).symm⟩

theorem squareScalarAdjoint_shear_top433 (g : GL I (Square k)) (C : Mat)
    (hg : g.val = jet 1 C) (x : Q) :
    squareScalarTop433 k I (squareScalarAdjointAction k I g x) = squareScalarTop433 k I x := by
  obtain ⟨A, B, rfl⟩ := squareScalar_representative433 k I x
  have h := squareScalarAdjoint_originalJet k I g 1 C A B (by simpa using hg)
  change (coords (squareScalarAdjointAction k I g (squareMatrixModScalarsMk k I (jet A B)))).1 =
    (coords (squareMatrixModScalarsMk k I (jet A B))).1
  rw [h, squareScalarCoordinateEquiv_matrixOf]
  simp

theorem squareScalarAdjoint_shear_fix_bottom433 (g : GL I (Square k)) (C : Mat)
    (hg : g.val = jet 1 C) (x : Q) (hx : squareScalarTop433 k I x = 0) :
    squareScalarAdjointAction k I g x = x := by
  obtain ⟨A, B, rfl⟩ := squareScalar_representative433 k I x
  change (coords (squareMatrixModScalarsMk k I (jet A B))).1 = 0 at hx
  rw [squareScalarCoordinateEquiv_matrixOf] at hx
  have hA : A ∈ Sc := (Submodule.Quotient.mk_eq_zero Sc).mp hx
  have hSpan : A ∈ Submodule.span k ({1} : Set Mat) := hA
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hSpan
  have hComm : C * A - A * C = 0 := by
    rw [← ha, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self]
  apply (coords).injective
  rw [squareScalarAdjoint_originalJet k I g (1 : GL I k) C A B (by simpa using hg),
    squareScalarCoordinateEquiv_matrixOf]
  simp [hComm]

#print axioms squareScalarAdjoint_shear_top433
#print axioms squareScalarAdjoint_shear_fix_bottom433

end TruncatedPolynomialCube433
