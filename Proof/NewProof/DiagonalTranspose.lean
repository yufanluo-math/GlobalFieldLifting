module

public import NewProof.DiagonalDual

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reduction is transposed to multiplication by a power of X
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries LiftingAudit
variable {k n : Type*} [Field k] [Fintype n]
    {p w : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

theorem topTrace_shift (m : ℕ) (hw : 0 < w) (a : Level k w) :
    topTrace k p (show 0 < m+w by omega) (principalAdicShift X m w a) =
      topTrace k p hw a := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [principalAdicShift_mk]
  change Algebra.trace (ZMod p) k (coeff (m+w-1) (X^m * f)) =
    Algebra.trace (ZMod p) k (coeff (w-1) f)
  rw [mul_comm, show m+w-1 = w-1+m by omega, coeff_mul_X_pow]

def slShift (m : ℕ) (D : sl n (Level k w)) : sl n (Level k (m+w)) :=
  ⟨D.val.map (principalAdicShift X m w), by
    change (D.val.map (principalAdicShift X m w)).trace = 0
    rw [← AddMonoidHom.map_trace, sl_trace, map_zero]⟩

theorem slShift_injective (m : ℕ) :
    Function.Injective (slShift (n := n) (k := k) (w := w) m) := by
  intro A B h
  exact Subtype.ext (Matrix.ext fun i j =>
    principalAdicShift_injective X X_ne_zero m w
      (congrArg (fun D : sl n (Level k (m+w)) => D.val i j) h))

theorem encode_transpose (m : ℕ) (hw : 0 < w) (Y : Matrix n n (Level k (m+w)))
    (D : sl n (Level k w)) :
    encode p (show 0 < m+w by omega) Y (slShift m D) =
      encode p hw (Y.map (principalAdicReduce X (show w ≤ m+w by omega))) D := by
  let q := principalAdicReduce (X : k⟦X⟧) (show w ≤ m+w by omega)
  have he : Y * (slShift m D).val = (Y.map q * D.val).map (principalAdicShift X m w) := by
    ext i j
    rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => principalAdicShift_mul _ _ _ _ _
  rw [encode_apply, encode_apply, trace_mul_comm, trace_mul_comm D.val,
    he, ← AddMonoidHom.map_trace, topTrace_shift m hw]

#print axioms encode_transpose
end NewProof.Diagonal
