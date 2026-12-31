module

public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section


/-! Replacing members of a regular sequence by positive powers. The last
element is handled on the unchanged intermediate quotient, then local
permutability moves any other element into that position. -/

namespace LiftingCharZero.PadicFixedDeterminant

open RingTheory.Sequence

variable {R : Type*} [CommRing R]

private theorem isWeaklyRegular_append_singleton_pow433
    {M : Type*} [AddCommGroup M] [Module R M]
    (rs : List R) (z : R) (n : ℕ) (h : IsWeaklyRegular M (rs ++ [z])) :
    IsWeaklyRegular M (rs ++ [z ^ n]) := by
  induction rs generalizing M with
  | nil =>
    simp only [List.nil_append, isWeaklyRegular_cons_iff] at h ⊢
    exact ⟨IsSMulRegular.pow n h.1, IsWeaklyRegular.nil _ _⟩
  | cons r rs ih =>
    simp only [List.cons_append, isWeaklyRegular_cons_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- Keep the preceding quotient fixed and replace the final regular element
by a positive power. -/
theorem isRegular_append_singleton_pow433
    {M : Type*} [AddCommGroup M] [Module R M]
    (rs : List R) (z : R) (n : ℕ) (hn : n ≠ 0) (h : IsRegular M (rs ++ [z])) :
    IsRegular M (rs ++ [z ^ n]) := by
  refine ⟨isWeaklyRegular_append_singleton_pow433 rs z n h.toIsWeaklyRegular, ?_⟩
  have hle : Ideal.ofList (rs ++ [z ^ n]) ≤ Ideal.ofList (rs ++ [z]) := by
    simp only [Ideal.ofList_append, Ideal.ofList_singleton]
    exact sup_le_sup le_rfl (Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self z hn))
  intro heq
  exact h.top_ne_smul (le_antisymm (heq.le.trans (Submodule.smul_mono_left hle)) le_top)

/-- Over a Noetherian local ring, raise the elements of a prefix of a
regular sequence to a positive power and retain its unmodified suffix. -/
theorem isRegular_map_pow_append433 [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (rs ss : List R) (n : ℕ) (hn : n ≠ 0) (h : IsRegular M (rs ++ ss)) :
    IsRegular M (rs.map (fun r => r ^ n) ++ ss) := by
  induction rs generalizing ss with
  | nil => exact h
  | cons z rs ih =>
    have hrot : IsRegular M ((rs ++ ss) ++ [z]) :=
      IsLocalRing.isRegular_of_perm h (List.perm_append_singleton z (rs ++ ss)).symm
    have hpower := isRegular_append_singleton_pow433 (rs ++ ss) z n hn hrot
    have hrest : IsRegular M (rs.map (fun r => r ^ n) ++ (ss ++ [z ^ n])) :=
      ih (ss ++ [z ^ n]) (by simpa only [List.append_assoc] using hpower)
    have hjoin : IsRegular M ((rs.map (fun r => r ^ n) ++ ss) ++ [z ^ n]) := by
      simpa only [List.append_assoc] using hrest
    exact IsLocalRing.isRegular_of_perm hjoin (List.perm_append_singleton (z ^ n) _)

/-- In a list ending with a regular element, the element is a nonzerodivisor
in the actual quotient by the preceding equations. -/
theorem isSMulRegular_quotient_ofList_of_append_singleton433
    (rs : List R) (z : R) (h : IsWeaklyRegular R (rs ++ [z])) :
    IsSMulRegular (R ⧸ Ideal.ofList rs) z := by
  have hi : rs.length < (rs ++ [z]).length := by simp
  have ht : (rs ++ [z]).take rs.length = rs := List.take_append_length
  have hz : (rs ++ [z])[rs.length]'hi = z := by
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  have htop : (Ideal.ofList rs • (⊤ : Submodule R R)) = Ideal.ofList rs := by
    change (Ideal.ofList rs * (⊤ : Ideal R)) = Ideal.ofList rs
    rw [← Ideal.one_eq_top, mul_one]
  have hlast := h.regular_mod_prev rs.length hi
  rw [ht, hz, htop] at hlast
  exact hlast

#print axioms isRegular_append_singleton_pow433
#print axioms isRegular_map_pow_append433
#print axioms isSMulRegular_quotient_ofList_of_append_singleton433

end LiftingCharZero.PadicFixedDeterminant
