module

public import RegularFrobeniusPrescription
public import RegularFrobeniusDVRQuotient

@[expose] public section


noncomputable section

open scoped MatrixGroups

namespace LiftingAudit.RegularStationaryNorm

open Matrix RegularFrobenius

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]

/-- When the framed Frobenius is stationary after reduction, the
root ratio is also one in the same coefficient ring. This is the
retained cyclotomic factor in the dual action. -/
theorem stationary_framed_diagonal_norm
    (f : R →+* S) (P : GL I R) (t : I → Rˣ) {i j : I} {Q : R}
    (hroot : (t i : R) = Q * (t j : R))
    (hstat : Matrix.GeneralLinearGroup.map f (framedDiagonal t P) = 1) :
    f Q = 1 := by
  let A := Matrix.GeneralLinearGroup.map f P
  let D := Matrix.GeneralLinearGroup.map f (diagonalUnit t)
  have h : A * D * A⁻¹ = 1 := by
    simpa only [A, D, framedDiagonal, map_mul, map_inv] using hstat
  have hd : D = 1 := by
    calc
      D = A⁻¹ * (A * D * A⁻¹) * A := by group
      _ = 1 := by rw [h, mul_one, inv_mul_cancel]
  have hred (k : I) : f (t k : R) = 1 := by
    have e := congrArg (fun X : GL I S => (X : Matrix I I S) k k) hd
    change f (Matrix.diagonal (fun l => (t l : R)) k k) = (1 : Matrix I I S) k k at e
    simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using e
  have hratio := congrArg f hroot
  rw [map_mul, hred, hred, mul_one] at hratio
  exact hratio.symm

theorem stationary_framed_norm_divisibility (π : R) (d : ℕ) (P : GL I R) (t : I → Rˣ)
    {i j : I} {Q : R} (hroot : (t i : R) = Q * (t j : R))
    (hstat : Matrix.GeneralLinearGroup.map (dvrReduce π d) (framedDiagonal t P) = 1) :
    π ^ d ∣ Q - 1 := by
  apply (reduction_eq_iff_dvd π d).mp
  rw [map_one]
  exact stationary_framed_diagonal_norm (dvrReduce π d) P t hroot hstat

#print axioms stationary_framed_norm_divisibility

end LiftingAudit.RegularStationaryNorm
