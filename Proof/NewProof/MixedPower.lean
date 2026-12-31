module

public import NewProof.GradedHeights
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Raising a marked diagonal inertia element to the p-power width.
Only its first-order term is used. In particular no diagonalization of
the current representation at the temporary stage is needed. -/
noncomputable section
namespace NewProof.Mixed
open Matrix Graded
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {p w r : ℕ} {π : R}

theorem freshman {A : Type*} [Semiring A] (x : A) (hp : p.Prime)
    (hz : (p:A) = 0) (hw : w = p^r) : (1+x)^w = 1+x^w := by
  have hw0 : 0 < w := hw.symm ▸ pow_pos hp.pos r
  rw [(Commute.one_left x).add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro k hk hk0
    have hk' : k ≠ p^r := by rw [← hw]; exact (Finset.mem_range.mp hk).ne
    obtain ⟨u,hu⟩ := hp.dvd_choose_pow hk0 hk'
    rw [hw,hu,Nat.cast_mul,hz,zero_mul,mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr hw0)).elim

theorem power_error (A : GL ι R) (hp : p.Prime) (hw : w = p^r)
    (hz : (p:R) ∈ I^(w+1)) :
    Deep I (w+1) ((A^w).val-1-(A.val-1)^w) := by
  let q := Ideal.Quotient.mk (I^(w+1))
  have hz' : (p : Matrix ι ι (R ⧸ I^(w+1))) = 0 := by
    have h : (p : R ⧸ I^(w+1)) = 0 := by
      rw [← map_natCast q]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
    ext i j
    by_cases he : i = j <;> simp [Matrix.natCast_apply,he,h]
  have hf := freshman (q.mapMatrix (A.val-1)) hp hz' hw
  rw [map_sub,map_one,add_sub_cancel] at hf
  have he : q.mapMatrix ((A^w).val-1-(A.val-1)^w) = 0 := by
    rw [Units.val_pow_eq_pow_val,map_sub,map_sub,map_one,map_pow,map_pow,map_sub,map_one,
      hf,add_sub_cancel_left,sub_self]
  intro i j
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg
    (fun X : Matrix ι ι (R ⧸ I^(w+1)) => X i j) he)

theorem power_congr {X Y : Matrix ι ι R} (hx : Deep I 1 X) (he : Deep I 2 (Y-X)) (n : ℕ) :
    Deep I n (X^n) ∧ Deep I (n+1) (Y^n-X^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,sub_self]
    exact ⟨fun i j => by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top,Deep.zero⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ⟨ih.1.mul hx,ih.1.mul_congr hx ih.2 he⟩

theorem diagonal_power (i : ι) (π : R) (hw : 1 ≤ w) :
    (single i i π)^w = single i i (π^w) := by
  induction w,hw using Nat.le_induction with
  | base => rw [pow_one,pow_one]
  | succ n _ ih => rw [pow_succ,ih,single_mul_single_same,pow_succ]

theorem marked_power (i : ι) (A : GL ι R) (hπ : π ∈ I) (hp : p.Prime) (hw : w = p^r)
    (hz : (p:R) ∈ I^(w+1)) (ha : Deep I 2 (A.val-1-single i i π)) :
    Deep I (w+1) ((A^w).val-1-single i i (π^w)) := by
  have hpos : 1 ≤ w := hw.symm ▸ pow_pos hp.pos r
  have hx : Deep I 1 (single i i π) := Deep.single i i (by rw [pow_one]; exact hπ)
  have h := (power_congr hx ha w).2
  rw [diagonal_power i π hpos] at h
  simpa only [sub_add_sub_cancel] using (power_error A hp hw hz).add h

theorem marked_power_principal (i : ι) (A : GL ι R) (hπ : π ∈ I)
    (hp : p.Prime) (hw : w = p^r) (hz : (p:R) ∈ I^(w+1))
    (ha : Deep I 2 (A.val-1-single i i π)) :
    A^w ∈ principal I w :=
  mem_principal.mpr ((Deep.single i i (Ideal.pow_mem_pow hπ w)).recover
    (marked_power i A hπ hp hw hz ha))

end NewProof.Mixed
