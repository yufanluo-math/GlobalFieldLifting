module

public import TraceZeroDiagonalPencil433
public import TraceZeroPrimePairing433

@[expose] public section


/-! The three diagonal tangent directions of Lemma 6.5, evaluated by
the original prime-field trace on the matrix quotient modulo scalars. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option hygiene false
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I k
local notation "e[" i "]" => (Matrix.single i i (1 : k) : Mat)
local notation "H[" i "," j "]" => ((traceZeroDiagonalDifference433 (k := k) i j).val : Mat)

theorem markedToral_oddDirections433 (i j : I) (hij : i ≠ j) :
    H[i,j] * H[i,j] = e[i] + e[j] := by
  change (e[i] - e[j]) * (e[i] - e[j]) = e[i] + e[j]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    one_mul, sub_zero, zero_sub, sub_neg_eq_add]

theorem markedToral_dyadicDirections433 (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    H[i,l] * H[i,j] = e[i] ∧ H[i,j] * H[i,l] = e[i] := by
  constructor
  · change (e[i] - e[l]) * (e[i] - e[j]) = e[i]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hil.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hjl.symm, one_mul, sub_zero]
  · change (e[i] - e[j]) * (e[i] - e[l]) = e[i]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hil, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hjl, one_mul, sub_zero]

theorem markedToral_exceptionalDirections433 (i j : I) (hij : i ≠ j) :
    H[i,j] * e[i] = e[i] ∧ e[i] * H[i,j] = e[i] := by
  change (e[i] - e[j]) * e[i] = e[i] ∧ e[i] * (e[i] - e[j]) = e[i]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    one_mul, sub_zero, and_self]

omit [DecidableEq I] in
theorem markedToral_traceBracket_zero433 (C H A : Mat) (hC : C*H = H*C) :
    (C * (H*A - A*H)).trace = 0 := by
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc C H A, ← Matrix.mul_assoc C A H,
    Matrix.trace_mul_cycle C A H, hC, sub_self]

variable [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local notation "Tr" => Algebra.trace (ZMod p) k
local notation "q" => (traceZeroScalarLine k I).mkQ
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)

theorem markedToral_nativePairing433 (i : I) (C : sl) (H A : Mat)
    (hC : C.val * H = H * C.val) (a b c : k) :
    traceZeroPrimePairing433 p i (q (a • (H*A-A*H))) (b • C) = 0 ∧
    traceZeroPrimePairing433 p i (q (c • a • H)) (b • C) = Tr (c * a * b * (C.val * H).trace) := by
  constructor
  · change traceZeroPrimePairing433 p i (Submodule.Quotient.mk (a • (H*A-A*H))) (b • C) = 0
    rw [traceZeroPrimePairing_mk433]
    change Tr (((b • C.val) * (a • (H*A-A*H))).trace) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      markedToral_traceBracket_zero433 C.val H A hC, smul_zero, smul_zero, map_zero]
  · change traceZeroPrimePairing433 p i (Submodule.Quotient.mk (c • a • H)) (b • C) = _
    rw [traceZeroPrimePairing_mk433]
    change Tr (((b • C.val) * (c • a • H)).trace) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul]
    apply congrArg (Tr)
    simp only [smul_eq_mul]
    ring

omit [Fintype I] [DecidableEq I] in
theorem markedToral_traceDetectsLog433 (c a : k) (ha : a ≠ 0) :
    (∀ b : k, Tr (c*a*b) = 0) ↔ c = 0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp (traceZeroPrimeTrace_mul_separates433 p (c*a) h)).resolve_right ha
  · rintro rfl b
    simp

#print axioms markedToral_oddDirections433
#print axioms markedToral_dyadicDirections433
#print axioms markedToral_exceptionalDirections433
#print axioms markedToral_nativePairing433
#print axioms markedToral_traceDetectsLog433
end LiftingAudit
