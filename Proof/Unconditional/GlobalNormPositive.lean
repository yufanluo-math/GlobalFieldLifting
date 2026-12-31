module

public import Unconditional.GlobalNormRoots

@[expose] public section


/-!
# Nonvanishing of a coefficient of a truncated Euler product

Use polynomials over the natural numbers to make positivity formal.
When one factor has a term of the specified degree and all other
factors have positive constant coefficient, that coefficient in the
product is positive.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open Polynomial Finset
set_option maxHeartbeats 1050000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 90000
set_option Elab.async false

def geometric (N d : ℕ) : ℕ[X] := ∑ i ∈ range (N+1), X^(d*i)

theorem geometric_coeff {i N : ℕ} (d : ℕ) (hi : i ≤ N) :
    0 < (geometric N d).coeff (d*i) := by
  rw [geometric,finsetSum_coeff]
  apply lt_of_lt_of_le _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  simp

theorem geometric_zero (N d : ℕ) : 0 < (geometric N d).coeff 0 := by
  simpa only [mul_zero] using geometric_coeff d (Nat.zero_le N)

theorem geometric_top {N d : ℕ} (hd : 0 < d) (dv : d ∣ N) :
    0 < (geometric N d).coeff N := by
  obtain ⟨i,hi⟩ := dv
  have le : i ≤ N := hi.symm ▸ Nat.le_mul_of_pos_left i hd
  have h := geometric_coeff d le
  rw [← hi] at h
  exact h

theorem coeff_prod_pos {P Q : ℕ[X]} {n : ℕ} (h : 0 < P.coeff n) (hQ : 0 < Q.coeff 0) :
    0 < (P*Q).coeff n := by
  rw [coeff_mul]
  refine lt_of_lt_of_le (Nat.mul_pos h hQ) ?_
  exact Finset.single_le_sum (f := fun a : ℕ × ℕ => P.coeff a.1 * Q.coeff a.2)
    (fun _ _ => Nat.zero_le _) (show (n,0) ∈ HasAntidiagonal.antidiagonal n from by simp)

theorem coeff_power_pos {P : ℕ[X]} (hp : 0 < P.coeff 0) (g : ℕ) : 0 < (P^g).coeff 0 := by
  induction g with
  | zero => simp
  | succ g ih => rw [pow_succ]; exact coeff_prod_pos ih hp

theorem coeff_positive_power {P : ℕ[X]} {n : ℕ} (hp : 0 < P.coeff 0)
    (hn : 0 < P.coeff n) {g : ℕ} (hg : 0 < g) : 0 < (P^g).coeff n := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  rw [pow_succ']
  exact coeff_prod_pos hn (coeff_power_pos hp _)

theorem coeff_positive_product {ι : Type} {s : Finset ι} (P : ι → ℕ[X])
    (hp : ∀ i, 0 < (P i).coeff 0) {n : ℕ} {i : ι} (hi : i ∈ s) (hn : 0 < (P i).coeff n) :
    0 < (∏ i ∈ s, P i).coeff n := by
  classical
  rw [← Finset.mul_prod_erase s P hi]
  apply coeff_prod_pos hn
  rw [coeff_zero_prod]
  exact Finset.prod_pos (fun i _ => hp i)

variable {R : Type} [CommRing R]

theorem geometric_inverse (x : R) {N d : ℕ} (hd : 0 < d) (hx : x^(N+1) = 0) :
    eval₂RingHom (Nat.castRingHom R) x (geometric N d) * (1 - x^d) = 1 := by
  have ex : eval₂RingHom (Nat.castRingHom R) x (X : ℕ[X]) = x := eval₂_X _ _
  rw [geometric,map_sum]
  simp only [map_pow,ex,pow_mul]
  rw [geom_sum_mul_neg,← pow_mul,pow_eq_zero_of_le (Nat.le_mul_of_pos_left _ hd) hx,sub_zero]

variable {B : Type} [Field B] [CharZero B]

omit [CharZero B] in
theorem coeff_equal_of_mod {N : ℕ} {P Q : B[X]}
    (h : Ideal.Quotient.mk (Ideal.span {(X : B[X])^(N+1)}) P =
        Ideal.Quotient.mk (Ideal.span {(X : B[X])^(N+1)}) Q) :
    P.coeff N = Q.coeff N := by
  obtain ⟨U,hu⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  rw [← sub_eq_zero,← coeff_sub,hu,coeff_X_pow_mul',if_neg (by omega)]

theorem degree_conflict {N : ℕ} {P : B[X]} {Q : ℕ[X]}
    (small : P.natDegree < N) (big : 0 < Q.coeff N)
    (he : ∀ (A : Type) [CommRing A] (f : B →+* A) (x : A), x^(N+1) = 0 →
      eval₂RingHom f x P = eval₂RingHom (Nat.castRingHom A) x Q) : False := by
  let I := Ideal.span {(X : B[X])^(N+1)}
  let q := Ideal.Quotient.mk I
  have h : q (X^(N+1)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  rw [map_pow] at h
  have eq := he _ (q.comp C) (q X) h
  have h1 : eval₂RingHom (q.comp C) (q X) P = q P := by
    clear small he eq
    induction P using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial]
      change eval₂ (q.comp C) (q X) _ = _
      rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,RingHom.comp_apply,map_mul,map_pow]
  have h2 : eval₂RingHom (Nat.castRingHom (B[X] ⧸ I)) (q X) Q = q (Q.map (Nat.castRingHom B)) := by
    clear big he eq
    induction Q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,Polynomial.map_add,map_add,ha,hb]
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial]
      change eval₂ _ _ _ = _
      rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow]
      simp
  rw [h1,h2] at eq
  have ec := coeff_equal_of_mod eq
  rw [coeff_eq_zero_of_natDegree_lt small,coeff_map] at ec
  exact ((Nat.cast_ne_zero (R := B)).mpr big.ne') ec.symm

#print axioms degree_conflict
end GlobalProof.FF.Kummer.Norm
end
