module

public import NewProof.AuxTame

@[expose] public section


/-!
# The two divisibility assertions in the interval version of Lemma 9.3

Only the upper bound is used in solving for the conjugating matrix.
Only the lower bound is used to prove triviality on the small levels.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof NewProof.AuxTame Matrix LiftingAudit IsDiscreteValuationRing
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
    {D y π : R} {s t q d : ℕ} {x : I → Rˣ} {h : i ≠ j}
local notation "M" => Matrix I I R

/-- A common multiple for all off-diagonal denominators. -/
def Upper (D : R) (x : I → Rˣ) : Prop :=
  ∀ a b, a ≠ b → ratio x a b ∣ D

/-- A common divisor for the same denominators. -/
def Lower (D : R) (x : I → Rˣ) : Prop :=
  ∀ a b, a ≠ b → D ∣ ratio x a b

omit [Fintype I] [DecidableEq I] in
theorem value_ratio [IsDomain R] [IsDiscreteValuationRing R] (x : I → Rˣ) (a b : I) :
    addVal R (ratio x a b) = addVal R ((x b:R) - (x a:R)) := by
  symm
  rw [addVal_eq_iff_associated]
  exact ⟨(x b)⁻¹,by rw [sub_mul,Units.mul_inv,ratio]⟩

omit [Fintype I] [DecidableEq I] in
theorem upper_of_value [IsDomain R] [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (hx : ∀ a b, a ≠ b → addVal R ((x a:R) - (x b:R)) ≤ t) :
    Upper (π^t) x := by
  intro a b hab
  rw [← addVal_le_iff_dvd,hπ.addVal_pow,value_ratio]
  exact hx b a hab.symm

omit [Fintype I] [DecidableEq I] in
theorem lower_of_value [IsDomain R] [IsDiscreteValuationRing R] (hπ : Irreducible π)
    (hx : ∀ a b, a ≠ b → (s : ℕ∞) ≤ addVal R ((x a:R) - (x b:R))) :
    Lower (π^s) x := by
  intro a b hab
  rw [← addVal_le_iff_dvd,hπ.addVal_pow,value_ratio]
  exact hx b a hab.symm

theorem box_upper [IsDomain R] [IsDiscreteValuationRing R] (B : Box π d q x h y)
    (hπ : Irreducible π) (ht : t < d)
    (hx : ∀ a b, a ≠ b → addVal R ((x a:R) - (x b:R)) ≤ t) :
    Upper (π^t) B.v := by
  apply upper_of_value hπ
  intro a b hab
  let u := (x a:R) - (x b:R)
  let v := (B.v a:R) - (B.v b:R)
  have hd : π ^ d ∣ v - u := by
    unfold v u
    rw [sub_sub_sub_comm]
    exact dvd_sub (B.nearV a) (B.nearV b)
  have hv : addVal R u < addVal R (v-u) :=
    (hx a b hab).trans_lt ((ENat.natCast_lt_natCast.mpr ht).trans_le
      (by rw [← hπ.addVal_pow]; exact addVal_le_iff_dvd.mpr hd))
  have he := (addVal R).map_add_eq_of_lt_left hv
  rw [add_sub_cancel] at he
  exact he.le.trans (hx a b hab)

theorem Upper.solve (h : Upper D x) (A : Matrix I I R) :
    ∃ U : Matrix I I R, ∀ a b, a ≠ b → cob (X x) U a b = D * A a b := by
  classical
  have hex (a b : I) : ∃ z : R, a ≠ b → ratio x a b * z = D * A a b := by
    by_cases hab : a = b
    · exact ⟨0,fun hn => (hn hab).elim⟩
    obtain ⟨u,hu⟩ := h a b hab
    refine ⟨u * A a b,fun _ => ?_⟩
    rw [← mul_assoc, ← hu]
  choose U hU using hex
  refine ⟨Matrix.of U,fun a b hab => ?_⟩
  rw [cob_X]
  exact hU a b hab

theorem Upper.zero [IsDomain R] (h : Upper D x) (hD : D ≠ 0) {U : Matrix I I R}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = 0) :
    U = diagonal (fun a => U a a) := by
  apply off_diagonal_zero
  intro a b hab
  have hz := hU a b hab
  rw [cob_X] at hz
  have hn : ratio x a b ≠ 0 := ne_zero_of_dvd_ne_zero hD (h a b hab)
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem Upper.inertia_difference [IsDomain R] (h : Upper D x) (hD : D ≠ 0) (hij : i ≠ j)
    (y : R) {U V : Matrix I I R}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = cob (X x) V a b) :
    ∃ b : R, cob (Y hij y) U - cob (Y hij y) V = b • N i j := by
  have he := h.zero hD (U := U - V) (by
    intro a b hab
    rw [map_sub,Matrix.sub_apply,hU a b hab,sub_self])
  rw [← map_sub,he,cob_Y_diag]
  exact ⟨_,rfl⟩

#print axioms box_upper
#print axioms Upper.solve
#print axioms Upper.inertia_difference
end GlobalProof.FF.TameBounds
end
