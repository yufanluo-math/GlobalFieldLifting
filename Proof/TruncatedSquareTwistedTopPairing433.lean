module

public import TruncatedSquareTwistedAdjoint433
public import TruncatedSquareRankTwoShearConjugation433
public import TruncatedSquareScalarShear433
public import TraceZeroAlternatingEquivariance433

@[expose] public section


/-! On the same actual square quotient, the top pairs with the residual
trace-zero adjoint after applying the original prime-field twist. -/
noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433

set_option Elab.async false
set_option maxHeartbeats 1900000
set_option quotPrecheck false

variable {k I G : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I] [Group G]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "S" => Square k
local notation "Q" => SquareMatrixModScalars k I
local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "top" => squareScalarTop433 k I
local notation "T" => Algebra.trace P k
local notation "s₀" => squareConstantCoeff433 k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

def primeFieldUnitTwist433 (χ : G →* Pˣ) : G →* kˣ :=
  (Units.map (algebraMap P k).toMonoidHom).comp χ

omit [Fintype k] in
theorem squareConstantCoeff_smulMatrix433 (a : k) (B : Matrix I I S) :
    (s₀).mapMatrix (squareConstant k a • B) = a • (s₀).mapMatrix B := by
  ext i j
  change s₀ (squareConstant k a * B i j) = a * s₀ (B i j)
  rw [map_mul]
  congr 1
  change (Polynomial.C a).coeff 0 = a
  simp only [Polynomial.coeff_C_zero]

theorem squareTwistedAdjoint_top_pair433 (i₀ : I)
    (χ : G →* Pˣ) (r : G →* GL I S) (g : G) (v : Q) (Y : sl) :
    let s := GeneralLinearGroup.map s₀ (r g)
    let A := squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r
    traceZeroPrimePairing433 p i₀ (top (A g v)) (traceZeroAdjoint433 s Y) =
      (χ g).val * traceZeroPrimePairing433 p i₀ (top v) Y := by
  obtain ⟨B, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k I) v
  let s := GeneralLinearGroup.map s₀ (r g)
  let u := algebraMap P k (χ g).val
  change traceZeroPrimePairing433 p i₀
    (top (squareTwistedAdjointAction433 k I (primeFieldUnitTwist433 p χ) r g
      (squareMatrixModScalarsMk k I B))) (traceZeroAdjoint433 s Y) =
        (χ g).val * traceZeroPrimePairing433 p i₀ (top (squareMatrixModScalarsMk k I B)) Y
  rw [squareTwistedAdjointAction_apply433]
  change traceZeroPrimePairing433 p i₀
    (top (squareMatrixModScalarsScale433 k I (squareConstant k u)
      (squareScalarAdjoint k I (r g) (squareMatrixModScalarsMk k I B)))) (traceZeroAdjoint433 s Y) = _
  rw [squareScalarAdjoint_mk, squareMatrixModScalarsScale_mk433]
  change traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk
    ((s₀).mapMatrix (squareConstant k u • ((r g).val * B * (r g)⁻¹.val))))
      (traceZeroAdjoint433 s Y) =
    (χ g).val * traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk ((s₀).mapMatrix B)) Y
  rw [squareConstantCoeff_smulMatrix433, map_mul, map_mul,
    traceZeroPrimePairing_mk433, traceZeroPrimePairing_mk433]
  change T ((traceZeroMatrixConj433 s Y.val * (u • traceZeroMatrixConj433 s
    ((s₀).mapMatrix B))).trace) = (χ g).val * T ((Y.val * (s₀).mapMatrix B).trace)
  rw [Matrix.mul_smul, Matrix.trace_smul, traceZeroMatrixConj_mul433, traceZeroMatrixConj_trace433]
  exact map_smul T (χ g).val _

#print axioms squareConstantCoeff_smulMatrix433
#print axioms squareTwistedAdjoint_top_pair433

end LiftingAudit
