module

public import NewProof.AuxTameMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Solving for the conjugating matrix with a common denominator
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix IsDiscreteValuationRing
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
    {D π : R} {s : ℕ} {x : I → Rˣ}

def Gap (D : R) (x : I → Rˣ) : Prop :=
  ∀ a b, a ≠ b → Associated D (ratio x a b)

omit [Fintype I] [DecidableEq I] in
theorem gap_of_addVal [IsDomain R] [IsDiscreteValuationRing R] (hp : Irreducible π)
    (h : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s) :
    Gap (π^s) x := by
  intro a b hab
  have he : Associated (π ^ s) ((x b : R) - (x a : R)) := by
    rw [← addVal_eq_iff_associated,hp.addVal_pow,h b a hab.symm]
  apply he.trans
  refine ⟨(x b)⁻¹,?_⟩
  rw [sub_mul,Units.mul_inv,ratio]

theorem Gap.solve (h : Gap D x) (A : Matrix I I R) :
    ∃ U : Matrix I I R, ∀ a b, a ≠ b → cob (X x) U a b = D * A a b := by
  classical
  have hex (a b : I) : ∃ z : R, a ≠ b → ratio x a b * z = D * A a b := by
    by_cases hab : a = b
    · exact ⟨0,fun hn => (hn hab).elim⟩
    obtain ⟨u,hu⟩ := h a b hab
    refine ⟨(u⁻¹ : Rˣ).val * A a b,fun _ => ?_⟩
    rw [← hu,mul_assoc D,← mul_assoc (u : R),Units.mul_inv,one_mul]
  choose U hU using hex
  refine ⟨Matrix.of U,fun a b hab => ?_⟩
  rw [cob_X]
  exact hU a b hab

omit [Fintype I] in
theorem off_diagonal_zero {U : Matrix I I R} (h : ∀ a b, a ≠ b → U a b = 0) :
    U = diagonal (fun a => U a a) := by
  ext a b
  by_cases hab : a = b
  · subst b; rw [diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hab,h a b hab]

theorem Gap.zero [IsDomain R] (h : Gap D x) (hD : D ≠ 0) {U : Matrix I I R}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = 0) :
    U = diagonal (fun a => U a a) := by
  apply off_diagonal_zero
  intro a b hab
  have hz := hU a b hab
  rw [cob_X] at hz
  have hn : ratio x a b ≠ 0 := (h a b hab).ne_zero_iff.mp hD
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem Gap.inertia_difference [IsDomain R] (h : Gap D x) (hD : D ≠ 0) (hij : i ≠ j)
    (y : R) {U V : Matrix I I R}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = cob (X x) V a b) :
    ∃ b : R, cob (Y hij y) U - cob (Y hij y) V = b • N i j := by
  have he := h.zero hD (U := U - V) (by
    intro a b hab
    rw [map_sub,Matrix.sub_apply,hU a b hab,sub_self])
  rw [← map_sub,he,cob_Y_diag]
  exact ⟨_,rfl⟩

#print axioms Gap.inertia_difference
end NewProof.AuxTame
