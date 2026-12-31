module

public import JordanCommutantCoordinates
public import ResidualMatrixUnitDeterminantLift

@[expose] public section


noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 325000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped BigOperators MatrixGroups

variable {R k : Type*} [CommRing R] [Field k]
variable {n : ℕ} (m : Fin n → ℕ)

/-- A residual unit in the literal Jordan centralizer lifts, with its
exact determinant prescribed by a multiplicative unit section. The
proof lifts each equal-length constant block with the desired
determinant and all remaining coordinates directly; it applies without
any restriction on the number or sizes of the Jordan blocks. -/
theorem lift_JordanCentralizer_unit (f : R →+* k) (hf : Function.Surjective f)
    (hu : ∀ x, IsUnit (f x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x)
    (B₀ : GL (Index m) k) (hB₀ : Commute B₀.val (shiftMatrix (m := m) 1)) :
    ∃ B : GL (Index m) R, GeneralLinearGroup.map f B = B₀ ∧
      Commute B.val (shiftMatrix (m := m) 1) ∧
      GeneralLinearGroup.det B = θ (GeneralLinearGroup.det B₀) := by
  classical
  obtain ⟨c₀, hgc₀⟩ : ∃ c₀, B₀.val = generatorMatrix c₀ :=
    ⟨_, commutant_eq_generatorMatrix B₀.val hB₀⟩
  have hc₀ (j : Fin n) (u v : Fin (m j)) : c₀ j j u v 0 = constantBlock B₀.val j u v := by
    rw [hgc₀]
    simp only [constantBlock, generatorMatrix, Fin.val_zero, le_rfl, Nat.sub_self, Nat.add_zero, and_self, if_true]
  have hunit (j : Fin n) : (constantBlock B₀.val j).det ≠ 0 := by
    intro hj
    have hdet := det_of_commutes_with_jordanShift B₀.val hB₀
    have hz : (∏ l : Fin n, (constantBlock B₀.val l).det ^ (l.val + 1)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_pow (Nat.succ_ne_zero j.val)])
    exact (GeneralLinearGroup.det B₀).isUnit.ne_zero (hdet.trans hz)
  let D₀ (j : Fin n) := GeneralLinearGroup.mkOfDetNeZero (constantBlock B₀.val j) (hunit j)
  let D (j : Fin n) := (lift_residual_matrix_with_section_det f hf hu θ hθ (D₀ j)).choose
  have hD (j : Fin n) := (lift_residual_matrix_with_section_det f hf hu θ hθ (D₀ j)).choose_spec
  have hDred (j : Fin n) (u v : Fin (m j)) : f ((D j).val u v) = constantBlock B₀.val j u v :=
    congrArg (fun A : GL (Fin (m j)) k => A.val u v) (hD j).1
  let c : ∀ i j : Fin n, Fin (m i) → Fin (m j) → ℕ → R := fun i j u v d =>
    if h : j = i then
      if d = 0 then (D i).val u (h ▸ v) else (hf (c₀ i j u v d)).choose
    else (hf (c₀ i j u v d)).choose
  have hc (i j : Fin n) (u : Fin (m i)) (v : Fin (m j)) (d : ℕ) :
      f (c i j u v d) = c₀ i j u v d := by
    by_cases hij : j = i
    · subst j
      by_cases hd : d = 0
      · subst d
        simp only [c, dite_true, if_true]
        exact (hDred i u v).trans (hc₀ i u v).symm
      · simp only [c, dite_true, if_neg hd]
        exact (hf (c₀ i i u v d)).choose_spec
    · simp only [c, dite_false, hij]
      exact (hf (c₀ i j u v d)).choose_spec
  let B := generatorMatrix c
  have hBred : B.map f = B₀.val := by
    rw [hgc₀]
    ext i j
    simp only [B, Matrix.map_apply, generatorMatrix]
    split_ifs
    · exact hc _ _ _ _ _
    · exact map_zero f
  have hCdet : GeneralLinearGroup.det B₀ =
      ∏ j : Fin n, GeneralLinearGroup.det (D₀ j) ^ (j.val + 1) := by
    apply Units.ext
    rw [Units.coe_prod]
    exact (det_of_commutes_with_jordanShift B₀.val hB₀).trans (by
      apply Finset.prod_congr rfl
      intro j _
      rw [Units.val_pow_eq_pow_val]
      rfl)
  have hBdet : B.det = (θ (GeneralLinearGroup.det B₀)).val := by
    rw [hCdet, map_prod, Units.coe_prod]
    change (generatorMatrix c).det = _
    rw [generatorMatrix_det]
    apply Finset.prod_congr rfl
    intro j _
    rw [map_pow, Units.val_pow_eq_pow_val, ← (hD j).2]
    have he : (Matrix.of fun u v : Fin (m j) => c j j u v 0) = (D j).val := by
      ext u v
      simp [c]
    rw [he]
    rfl
  let Bunit := Matrix.GeneralLinearGroup.mk'' B (by rw [hBdet]; exact (θ _).isUnit)
  exact ⟨Bunit, Units.ext hBred, generatorMatrix_commutes c, Units.ext hBdet⟩

#print axioms lift_JordanCentralizer_unit

end LiftingCharZero.TameJordan
