module

public import IntegralWindowAlgebra
public import RegularFrobeniusPrescription

@[expose] public section


noncomputable section

open scoped BigOperators MatrixGroups

namespace LiftingAudit.NativeEliminationWindow

open Matrix RegularFrobenius IntegralWindowAlgebra

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I] [IsLocalRing O]

/-- Correct the determinant at the third coordinate. Both root
coordinates retain the same multiplier, exactly and integrally. -/
theorem elimination_diagonal_correction (π : O) (hπ : π ∈ IsLocalRing.maximalIdeal O)
    {A : ℕ} (hA : 0 < A) (i j k : I) (hik : i ≠ k) (hjk : j ≠ k)
    (c : I → O) (htr : ∑ a, c a = 0) (hc : c i = c j) :
    ∃ u : I → Oˣ, u i = u j ∧ GeneralLinearGroup.det (diagonalUnit u) = 1 ∧
      matRed π (A+A) (diagonalUnit u).val =
        matRed π (A+A) (1 + π^A • diagonal c) := by
  let res := IsLocalRing.residue O
  have πzero : res π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have hb (a : I) : IsUnit (1+π^A*c a) := by
    apply isUnit_of_map_unit res
    rw [map_add, map_one, map_mul, map_pow, πzero, zero_pow hA.ne', zero_mul, add_zero]
    exact isUnit_one
  let b (a : I) := (hb a).unit
  have hbval (a : I) : (b a : O) = 1+π^A*c a := (hb a).unit_spec
  let D := (1 : Matrix I I O) + π^A • diagonal c
  have hD : (diagonalUnit b).val = D := by
    ext a a'
    by_cases h : a = a'
    · subst a'
      simp [D, diagonalUnit, hbval, Matrix.add_apply]
    · simp [D, diagonalUnit, h]
  let d := GeneralLinearGroup.det (diagonalUnit b)
  have hd : (d : O) = D.det := by
    change (diagonalUnit b).val.det = _
    rw [hD]
  let q := red π (A+A)
  have sq : q (π^A) * q (π^A) = 0 := red_power_mul_zero π le_rfl
  have traceReduction : trace (q.mapMatrix (diagonal c)) = 0 := by
    simp [trace, RingHom.mapMatrix_apply, Matrix.diag_apply, ← map_sum, htr]
  have hdRed : q (d : O) = 1 := by
    rw [hd, RingHom.map_det, show D = 1+π^A • diagonal c from rfl, map_add, map_one,
      mapMatrix_scalar, determinant_square_zero _ _ sq, traceReduction, mul_zero, add_zero]
  have hdInvRed : q (↑d⁻¹ : O) = 1 := by
    have h := congrArg q (Units.inv_mul d)
    simpa only [map_mul, hdRed, mul_one, map_one] using h
  let w (a : I) : Oˣ := if a = k then d⁻¹ else 1
  let u (a : I) : Oˣ := w a * b a
  have huEq : u i = u j := by
    apply Units.ext
    simp [u, w, hik, hjk, hbval, hc]
  have hprod_w : ∏ a, w a = d⁻¹ := by simp [w]
  have hprod_b : ∏ a, b a = d := by
    apply Units.ext
    change ((↑(∏ a, b a) : O)) = det (diagonal fun a => (b a : O))
    rw [Matrix.det_diagonal]
    simp
  have hprod_u : ∏ a, u a = 1 := by
    rw [show (∏ a, u a) = (∏ a, w a) * ∏ a, b a from Finset.prod_mul_distrib,
      hprod_w, hprod_b, inv_mul_cancel]
  refine ⟨u, huEq, ?_, ?_⟩
  · apply Units.ext
    change det (diagonal fun a => (u a : O)) = (1 : O)
    rw [Matrix.det_diagonal]
    simpa using congrArg (fun v : Oˣ => (v : O)) hprod_u
  · have huRed (a : I) : q (↑(u a) : O) = q (↑(b a) : O) := by
      by_cases hak : a = k <;> simp [u, w, hak, hdInvRed]
    change q.mapMatrix (diagonalUnit u).val = q.mapMatrix D
    rw [← hD]
    ext a b'
    by_cases h : a = b'
    · subst b'
      simpa [diagonalUnit, RingHom.mapMatrix_apply] using huRed a
    · simp [diagonalUnit, RingHom.mapMatrix_apply, h]

#print axioms elimination_diagonal_correction

end LiftingAudit.NativeEliminationWindow
