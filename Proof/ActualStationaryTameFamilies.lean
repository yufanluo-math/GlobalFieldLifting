module

public import ActualTraceZeroCoefficients
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-! The matrix-only interface from the original checked source.
The real-place proof imports only near-identity invertibility, relative
conjugation, and the named coefficient-window definitions used by these
proofs. These exact source declarations require no continuous-cochain module. -/

noncomputable section

namespace ActualStationaryTameFamilies

open Matrix ActualTraceZeroCoefficients

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

/-- Entrywise reduction modulo the actual principal power. -/
abbrev red (π : O) (r : ℕ) : O →+* RingAt O π r := Ideal.Quotient.mk (PowerIdeal O π r)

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
  have inclusion : PowerIdeal O π t ≤ PowerIdeal O π r :=
    Ideal.span_le.mpr (by
      intro x hx
      have eq : x = π^t := Set.mem_singleton_iff.mp hx
      rw [eq]
      exact Ideal.mem_span_singleton.mpr (pow_dvd_pow π h))
  exact congrArg ((Ideal.Quotient.factor inclusion).mapMatrix) equal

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

#print axioms red
#print axioms matRed
#print axioms mapMatrix_scalar
#print axioms red_power_zero
#print axioms red_power_mul_zero
#print axioms matRed_weaken
#print axioms near_identity_unit
#print axioms relative_conjugation

end ActualStationaryTameFamilies
