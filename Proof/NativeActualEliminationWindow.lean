module

public import NativeEliminationRootMatrices
public import NativeEliminationDiagonalCorrection

@[expose] public section


noncomputable section

open scoped BigOperators MatrixGroups

namespace LiftingAudit.NativeEliminationWindow

open Matrix RegularFrobenius IntegralWindowAlgebra

variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I]

theorem diagonalUnit_mul (a b : I → Oˣ) :
    diagonalUnit a * diagonalUnit b = diagonalUnit (a*b) := by
  apply Units.ext
  change diagonal (fun i => (a i : O)) * diagonal (fun i => (b i : O)) =
    diagonal (fun i => (a i : O)*(b i : O))
  rw [Matrix.diagonal_mul_diagonal]

theorem scaled_red_zero (π : O) (A r : ℕ) (M : Matrix I I O)
    (zero : matRed π r M = 0) : matRed π (A+r) (π^A • M) = 0 := by
  ext a b
  have h := congrArg (fun Z : Matrix I I (RingAt O π r) => Z a b) zero
  change red π r (M a b) = 0 at h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  change red π (A+r) ((π^A : O) * M a b) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr ⟨z, by rw [hz, ← mul_assoc, ← pow_add]⟩

variable [IsLocalRing O]

/-- At any integral diagonal seed with exact unit-slope Frobenius gaps
and root amplitude of depth at least 3s, every elimination direction
is realized at every depth A ≥ 3s. The new seed has the same determinant
and exact root ratio; both congruence balls are preserved. -/
theorem realize_integral_elimination_window
    (π : O) (hπ : π ∈ IsLocalRing.maximalIdeal O) {s r A : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) (hA : 3*s ≤ A)
    (i j : I) (hij : i ≠ j) (t : I → Oˣ) (Q : ℕ)
    (ratio : (t i : O) = (Q : O) * (t j : O))
    (u : I → I → Oˣ)
    (gap : ∀ k l, k ≠ l → (t k : O) - (t l : O) = π^s * (u k l : O) * (t l : O))
    (η : O) (C : Matrix I I O) (hC : C.trace = 0)
    (diagonalCondition : (∀ a, C a a = 0) ∨ (C i i = C j j ∧ ∃ k, i ≠ k ∧ j ≠ k))
    (c : O) :
    let X := diagonalUnit t
    let Y := rootUnit i j hij (π^(3*s)*η)
    ∃ (P : GL I O) (m : I → Oˣ) (a : O),
      m i = m j ∧ GeneralLinearGroup.det (diagonalUnit m) = 1 ∧
      matRed π (2*s) P.val = 1 ∧ matRed π (3*s) (diagonalUnit m).val = 1 ∧
      a = π^(3*s)*η + π^A*c ∧ (π^(3*s) ∣ a) ∧
      let X' := P * diagonalUnit (m*t) * P⁻¹
      let Y' := P * rootUnit i j hij a * P⁻¹
      X'*Y'*X'⁻¹ = Y'^Q ∧ GeneralLinearGroup.det X' = GeneralLinearGroup.det X ∧
        GeneralLinearGroup.det Y' = GeneralLinearGroup.det Y ∧
        matRed π (A+r) (X'*X⁻¹).val = matRed π (A+r) (1+π^A • C) ∧
        matRed π (A+r) (Y'*Y⁻¹).val =
          matRed π (A+r) (1+π^A • (c • rootMatrix i j)) := by
  intro X Y
  let Cd := diagonal (fun a => C a a)
  let Z := C - Cd
  have Zdiag (a : I) : Z a a = 0 := by simp [Z, Cd, Matrix.sub_apply]
  obtain ⟨B, hB⟩ := exists_divided_frobenius_direction π s t u gap Z Zdiag
  obtain ⟨ZY, hZY, redZY⟩ := deep_inertia_divided_direction π s r hrs i j hij η B
  have hm : ∃ m : I → Oˣ, m i = m j ∧ GeneralLinearGroup.det (diagonalUnit m) = 1 ∧
      matRed π (A+A) (diagonalUnit m).val = matRed π (A+A) (1+π^A • Cd) := by
    rcases diagonalCondition with zero | ⟨same, k, hik, hjk⟩
    · have hCd : Cd = 0 := by simp [Cd, zero]
      have dOne : diagonalUnit (1 : I → Oˣ) = 1 := by
        apply Units.ext
        ext a b
        simp [diagonalUnit, Matrix.diagonal, Matrix.one_apply]
      use 1
      simp [dOne, hCd]
    · exact elimination_diagonal_correction π hπ (by omega) i j k hik hjk (fun a => C a a) hC same
  obtain ⟨m, hme, detm, rm⟩ := hm
  let Mx := diagonalUnit m
  let My := rootUnit i j hij (π^A*c)
  let a := π^(3*s)*η + π^A*c
  have hMy : My*Y = rootUnit i j hij a := by
    dsimp [My, Y, a]
    rw [rootUnit_mul, add_comm]
  have hMx : Mx*X = diagonalUnit (m*t) := diagonalUnit_mul m t
  have hRatio : ((m*t) i : O) = (Q : O) * ((m*t) j : O) := by
    change (m i : O) * (t i : O) = (Q : O) * ((m j : O) * (t j : O))
    rw [hme, ratio, mul_left_comm]
  have tame : (Mx*X)*(My*Y)*(Mx*X)⁻¹ = (My*Y)^Q := by
    rw [hMx, hMy]
    exact diagonal_root_relation i j hij (m*t) a Q hRatio
  have detMy : GeneralLinearGroup.det My = 1 := det_rootUnit i j hij (π^A*c)
  have myVal : My.val = 1+π^A • (c • rootMatrix i j) := by
    change (rootUnit i j hij (π^A*c)).val = _
    rw [rootUnit_val, smul_smul]
  obtain ⟨P, Pform, tame', dx, dy, rx, ry⟩ := realize_pair_with_multipliers π hπ hr
    (by omega : r+s ≤ A) X Y Mx My Q detm detMy tame B Z ZY Cd (c • rootMatrix i j)
    hB hZY (matRed_weaken π (by omega : A+r ≤ A+A) _ _ rm) (congrArg (matRed π (A+r)) myVal)
  obtain ⟨redP, redM⟩ := realization_stays_in_parameter_balls π (R := 2*s) (cap := s)
    (by omega : 2*s+s ≤ A) P.val Mx.val Cd B Pform rm
  have redM' : matRed π (3*s) Mx.val = 1 := by
    rwa [show 3*s = 2*s+s by omega]
  have adiv : π^(3*s) ∣ a := by
    exact dvd_add (dvd_mul_right _ _) (dvd_trans (pow_dvd_pow _ hA) (dvd_mul_right _ _))
  have Csum : Cd + Z = C := by dsimp [Z]; abel
  have ysum : matRed π (A+r) (1+π^A • (c • rootMatrix i j + ZY)) =
      matRed π (A+r) (1+π^A • (c • rootMatrix i j)) := by
    rw [smul_add, ← add_assoc, map_add, scaled_red_zero π A r ZY redZY, add_zero]
  refine ⟨P, m, a, hme, detm, redP, redM', rfl, adiv, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [← hMx, ← hMy, mul_assoc] using tame'
  · simpa only [← hMx, mul_assoc] using dx
  · simpa only [← hMy, mul_assoc] using dy
  · simpa only [← hMx, Csum, mul_assoc] using rx
  · simpa only [← hMy, ysum, mul_assoc] using ry

#print axioms scaled_red_zero
#print axioms realize_integral_elimination_window

end LiftingAudit.NativeEliminationWindow
