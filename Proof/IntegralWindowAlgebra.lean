module

public import RegularFrobeniusDVRQuotient
public import RegularFrobeniusPrescription
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section


/-! Integral matrix identities used in the regular-root elimination window.
    Ported from the corresponding Lean 4.19 algebra, over the same
    actual power quotients as the selected-prime calculation. -/

noncomputable section

open scoped MatrixGroups

namespace LiftingAudit.IntegralWindowAlgebra

open Matrix Polynomial RegularFrobenius

section Determinant
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

private theorem square_zero_eval (f : R[X]) (a : R) (nilpotent : a * a = 0) :
    f.eval a = f.coeff 0 + a * f.coeff 1 := by
  rw [Polynomial.eval_eq_sum_range' (n := f.natDegree + 2) (by omega),
    Finset.sum_range_succ', Finset.sum_range_succ']
  have vanish (i : ℕ) : a ^ (1 + (i + 1)) = 0 := by
    rw [show 1 + (i + 1) = i + 1 + 1 by omega,
      pow_succ, pow_succ, mul_assoc, nilpotent, mul_zero]
  simp [vanish, add_comm, mul_comm]

theorem determinant_square_zero (A : Matrix I I R) (a : R) (nilpotent : a * a = 0) :
    (1 + a • A).det = 1 + a * Matrix.trace A := by
  let L : Matrix I I (R[X]) := 1 + (Polynomial.X : R[X]) • A.map Polynomial.C
  have specialized : (Polynomial.evalRingHom a).mapMatrix L = 1 + a • A := by
    ext i j
    change Polynomial.eval a ((if i = j then 1 else 0) + Polynomial.X * Polynomial.C (A i j)) =
      (if i = j then 1 else 0) + a * A i j
    split_ifs <;> simp only [Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_C]
  rw [← specialized, ← RingHom.map_det]
  change L.det.eval a = _
  rw [square_zero_eval _ _ nilpotent, Matrix.coeff_det_one_add_X_smul_one]
  congr 1
  simpa [L, add_comm] using coeff_det_X_add_C_zero A (1 : Matrix I I R)

end Determinant

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

abbrev RingAt (O : Type*) [CommRing O] (π : O) (r : ℕ) := DVRMod π r

/-- Entrywise reduction modulo the actual principal power. -/
abbrev red (π : O) (r : ℕ) : O →+* RingAt O π r := dvrReduce π r

abbrev matRed (π : O) (r : ℕ) : Matrix I I O →+* Matrix I I (RingAt O π r) :=
  (red π r).mapMatrix

theorem mapMatrix_scalar {S : Type*} [CommRing S] (q : O →+* S) (a : O)
    (B : Matrix I I O) : q.mapMatrix (a • B) = q a • q.mapMatrix B := by
  ext i j
  exact q.map_mul a (B i j)

theorem red_power_zero (π : O) {r a : ℕ} (h : r ≤ a) : red π r (π^a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow π h))

theorem red_power_mul_zero (π : O) {r a b : ℕ} (h : r ≤ a+b) :
    red π r (π^a) * red π r (π^b) = 0 := by
  rw [← map_mul, ← pow_add, red_power_zero π h]

theorem matRed_weaken (π : O) {r t : ℕ} (h : r ≤ t) (X Y : Matrix I I O)
    (equal : matRed π t X = matRed π t Y) : matRed π r X = matRed π r Y := by
  exact congrArg ((dvrReduceBetween π h).mapMatrix) equal

theorem near_identity_unit [IsLocalRing O] (π : O)
    (πmax : π ∈ IsLocalRing.maximalIdeal O) {h : ℕ} (pos : 0 < h) (sign : O)
    (B : Matrix I I O) : IsUnit (1 + (sign*π^h) • B) := by
  let res := IsLocalRing.residue O
  have πzero : res π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr πmax
  have reduced : res.mapMatrix (1 + (sign*π^h) • B) = 1 := by
    rw [map_add, map_one, mapMatrix_scalar, map_mul, map_pow, πzero, zero_pow pos.ne',
      mul_zero, zero_smul, add_zero]
  apply (Matrix.isUnit_iff_isUnit_det _).2
  apply isUnit_of_map_unit res
  rw [RingHom.map_det, reduced, Matrix.det_one]
  exact isUnit_one

private theorem conjugation_relative_exact (P Pinv X Xinv : Matrix I I O)
    (pRight : P*Pinv=1) (xRight : X*Xinv=1) :
    P*X*Pinv*Xinv = 1 + (P*X-X*P)*Pinv*Xinv := by
  rw [sub_mul, mul_assoc X P Pinv, pRight, mul_one, sub_mul, xRight]
  abel

/-- Entrywise reduction of the relative conjugation. Its error is
bounded using only the upper bound on the divided directions. -/
theorem relative_conjugation (π : O) {A cap r : ℕ} (width : r+cap ≤ A)
    (P Pinv X Xinv B Z : Matrix I I O)
    (pForm : P = 1 - π^(A-cap) • B) (pRight : P*Pinv=1) (xRight : X*Xinv=1)
    (divided : X*B-B*X = π^cap • (Z*X)) :
    matRed π (A+r) (P*X*Pinv*Xinv) = matRed π (A+r) (1+π^A • Z) := by
  let q := red π (A+r)
  let qM : Matrix I I O →+* Matrix I I (RingAt O π (A+r)) := q.mapMatrix
  have comm : P*X-X*P = π^A • (Z*X) := by
    rw [pForm, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    rw [show X - π^(A-cap) • (B*X) - (X - π^(A-cap) • (X*B)) =
      π^(A-cap) • (X*B) - π^(A-cap) • (B*X) by abel, ← smul_sub, divided,
      smul_smul, ← pow_add, Nat.sub_add_cancel (by omega : cap ≤ A)]
  have nearInverse : Pinv = 1 + π^(A-cap) • (B*Pinv) := by
    have h := pRight
    rw [pForm, sub_mul, one_mul, smul_mul_assoc, sub_eq_iff_eq_add] at h
    exact h
  rw [conjugation_relative_exact P Pinv X Xinv pRight xRight, comm,
    smul_mul_assoc, smul_mul_assoc]
  change qM (1+π^A • (Z*X*Pinv*Xinv)) = qM (1+π^A • Z)
  rw [map_add, map_add, mapMatrix_scalar, mapMatrix_scalar]
  suffices h : q (π^A) • qM (Z*X*Pinv*Xinv) = q (π^A) • qM Z by rw [h]
  have erase : q (π^A)*q (π^(A-cap)) = 0 := red_power_mul_zero π (by omega)
  rw [nearInverse, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
    map_add, mapMatrix_scalar, smul_add, smul_smul, erase, zero_smul, add_zero,
    mul_assoc Z X Xinv, xRight, mul_one]

/-- A determinant-correct unramified variation adds its linear
Frobenius coefficient to the divided conjugation variation. -/
theorem relative_mul_conjugation (π : O) {A cap r : ℕ} (width : r+cap ≤ A)
    (P Pinv X Xinv B Z M C : Matrix I I O)
    (pForm : P = 1 - π^(A-cap) • B) (pRight : P*Pinv=1) (pLeft : Pinv*P=1)
    (xRight : X*Xinv=1) (divided : X*B-B*X = π^cap • (Z*X))
    (mRed : matRed π (A+r) M = matRed π (A+r) (1+π^A • C)) :
    matRed π (A+r) (P*M*X*Pinv*Xinv) = matRed π (A+r) (1+π^A • (C+Z)) := by
  let q := red π (A+r)
  let qM : Matrix I I O →+* Matrix I I (RingAt O π (A+r)) := q.mapMatrix
  let a := q (π^A)
  let b := q (π^(A-cap))
  have ab : a*b = 0 := red_power_mul_zero π (by omega)
  have aa : a*a = 0 := red_power_mul_zero π (by omega)
  have nearP : qM P = 1-b • qM B := by
    rw [pForm, map_sub, map_one, mapMatrix_scalar]
  have nearPinv : qM Pinv = 1+b • qM (B*Pinv) := by
    have h := pRight
    rw [pForm, sub_mul, one_mul, smul_mul_assoc, sub_eq_iff_eq_add] at h
    conv => lhs; rw [h]
    rw [map_add, map_one, mapMatrix_scalar]
  have leftErase (V : Matrix I I (RingAt O π (A+r))) :
      a • (qM P*V) = a • V := by
    rw [nearP, sub_mul, one_mul, smul_mul_assoc, smul_sub, smul_smul, ab, zero_smul, sub_zero]
  have rightErase (V : Matrix I I (RingAt O π (A+r))) :
      a • (V*qM Pinv) = a • V := by
    rw [nearPinv, mul_add, mul_one, mul_smul_comm, smul_add, smul_smul, ab, zero_smul, add_zero]
  have conjugatedM : qM (P*M*Pinv) = 1+a • qM C := by
    have mr : qM M = 1+a • qM C := by
      change qM M = _ at mRed
      rw [mRed, map_add, map_one, mapMatrix_scalar]
    rw [map_mul, map_mul, mr, mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc,
      ← map_mul, pRight, map_one, rightErase, leftErase]
  have product : P*M*X*Pinv*Xinv = (P*M*Pinv)*(P*X*Pinv*Xinv) := by
    simp only [mul_assoc]
    rw [← mul_assoc Pinv P, pLeft, one_mul]
  have xRed : qM (P*X*Pinv*Xinv) = 1+a • qM Z := by
    have h := relative_conjugation π width P Pinv X Xinv B Z pForm pRight xRight divided
    change qM (P*X*Pinv*Xinv) = qM (1+π^A • Z) at h
    rw [h, map_add, map_one, mapMatrix_scalar]
  change qM (P*M*X*Pinv*Xinv) = qM (1+π^A • (C+Z))
  rw [product, map_mul, conjugatedM, xRed, map_add, map_one, mapMatrix_scalar,
    map_add, smul_add, add_mul, one_mul, mul_add, mul_one,
    mul_smul_comm, smul_mul_assoc, smul_smul, aa, zero_smul, add_zero]
  abel

/-- Change both generator bases before the combined conjugation. This
allows the deep-root amplitude variation, where Y itself changes. -/
theorem realize_pair_with_multipliers [IsLocalRing O] (π : O)
    (πmax : π ∈ IsLocalRing.maximalIdeal O) {A cap r : ℕ} (rpos : 0 < r) (width : r+cap ≤ A)
    (X Y Mx My : GL I O) (Q : ℕ) (detMx : GeneralLinearGroup.det Mx = 1)
    (detMy : GeneralLinearGroup.det My = 1)
    (tame : (Mx*X)*(My*Y)*(Mx*X)⁻¹ = (My*Y)^Q)
    (B ZX ZY Cx Cy : Matrix I I O)
    (frob : X.val*B-B*X.val = π^cap • (ZX*X.val))
    (inertia : Y.val*B-B*Y.val = π^cap • (ZY*Y.val))
    (rx : matRed π (A+r) Mx.val = matRed π (A+r) (1+π^A • Cx))
    (ry : matRed π (A+r) My.val = matRed π (A+r) (1+π^A • Cy)) :
    ∃ P : GL I O,
      P.val = 1-π^(A-cap) • B ∧
      let X' := P*Mx*X*P⁻¹
      let Y' := P*My*Y*P⁻¹
      X'*Y'*X'⁻¹ = Y'^Q ∧ GeneralLinearGroup.det X' = GeneralLinearGroup.det X ∧
        GeneralLinearGroup.det Y' = GeneralLinearGroup.det Y ∧
        matRed π (A+r) (X'*X⁻¹).val = matRed π (A+r) (1+π^A • (Cx+ZX)) ∧
        matRed π (A+r) (Y'*Y⁻¹).val = matRed π (A+r) (1+π^A • (Cy+ZY)) := by
  have hP : IsUnit ((1 : Matrix I I O)-π^(A-cap) • B) := by
    simpa only [neg_one_mul,neg_smul,sub_eq_add_neg] using
      near_identity_unit π πmax (h:=A-cap) (by omega) (-1) B
  let P : GL I O := hP.unit
  have pForm : P.val = 1-π^(A-cap) • B := hP.unit_spec
  refine ⟨P,pForm,?_,?_,?_,?_,?_⟩
  · have h := congrArg (MulAut.conj P) tame
    rw [map_mul, map_mul, map_inv, map_pow] at h
    simpa only [MulAut.conj_apply, mul_assoc] using h
  · simp [map_mul,map_inv,detMx,mul_assoc,mul_left_comm,mul_comm]
  · simp [map_mul,map_inv,detMy,mul_assoc,mul_left_comm,mul_comm]
  · exact relative_mul_conjugation π width P.val (P⁻¹).val X.val (X⁻¹).val B ZX Mx.val Cx
      pForm (Units.mul_inv P) (Units.inv_mul P) (Units.mul_inv X) frob rx
  · exact relative_mul_conjugation π width P.val (P⁻¹).val Y.val (Y⁻¹).val B ZY My.val Cy
      pForm (Units.mul_inv P) (Units.inv_mul P) (Units.mul_inv Y) inertia ry

/-- Integral transport congruent to identity does not change a literal
generator coordinate at that precision. -/
theorem stationary_transport (π : O) (r : ℕ) (P : GL I O) (Z : Matrix I I O)
    (near : matRed π r P.val = 1) :
    matRed π r (P.val*Z*(P⁻¹).val) = matRed π r Z := by
  have inverse : matRed π r (P⁻¹).val = 1 := by
    have h := congrArg (matRed π r) (Units.mul_inv P)
    simpa only [map_mul,near,map_one,one_mul] using h
  rw [map_mul,map_mul,near,inverse,one_mul,mul_one]

/-- A realization at depth A ≥ R+cap lies in the prescribed
conjugator and centralizer balls of radius R and R+cap. -/
theorem realization_stays_in_parameter_balls (π : O) {A R cap : ℕ} (bound : R+cap ≤ A)
    (P M C B : Matrix I I O) (pForm : P = 1-π^(A-cap) • B)
    (mForm : matRed π (A+A) M = matRed π (A+A) (1+π^A • C)) :
    matRed π R P = 1 ∧ matRed π (R+cap) M = 1 := by
  constructor
  · rw [pForm,map_sub,map_one,mapMatrix_scalar,red_power_zero π (by omega : R ≤ A-cap),
      zero_smul,sub_zero]
  · rw [matRed_weaken π (by omega : R+cap ≤ A+A) _ _ mForm,
      map_add,map_one,mapMatrix_scalar,red_power_zero π bound,zero_smul,add_zero]

#print axioms determinant_square_zero
#print axioms realize_pair_with_multipliers

end LiftingAudit.IntegralWindowAlgebra
