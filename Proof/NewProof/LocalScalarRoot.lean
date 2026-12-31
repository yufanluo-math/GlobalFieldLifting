module

public import NewProof.LocalCycleLimit
public import NewProof.AuxTameAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A principal-unit n-th root with its exact precision loss.
We allow n to be noninvertible, in particular at dyadic places.
The one-step lifts are compatible in the original adic ring. -/
noncomputable section
namespace NewProof.Local.Inertia
open AuxTame LiftingAudit

variable {R : Type} [CommRing R] {π q x y : R} {k n e t : ℕ}

theorem square_zero_pow {b : R} (hb : b*b = 0) (n : ℕ) :
    (1+b)^n = 1 + (n:R)*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,one_mul,mul_add,mul_one,mul_assoc,hb,mul_zero,add_zero,
      Nat.cast_succ,add_mul,one_mul]
    abel

theorem scalar_root_step (hq : (n:R)*q = π^e) (hk : e < k)
    (hx : π ∣ x-1) (hy : π^(k+e) ∣ y-x^n) :
    ∃ z, π^k ∣ z-x ∧ π^(k+e+1) ∣ y-z^n := by
  obtain ⟨b,hb⟩ := hy
  let v := π^k * (q*b)
  let f := principalAdicMk π (k+e+1)
  refine ⟨x*(1+v),⟨x*(q*b),?_⟩,?_⟩
  · unfold v
    ring
  have h₁ : π ∣ x^n-1 := by
    have he : principalAdicMk π 1 x = principalAdicMk π 1 1 := scalar_eq.mpr (by rwa [pow_one])
    have he' : principalAdicMk π 1 (x^n) = principalAdicMk π 1 1 := by
      rw [map_pow,he,map_one,one_pow]
    simpa only [pow_one] using scalar_eq.mp he'
  have hkill : f (x^n) * f (π^(k+e)) = f (π^(k+e)) := by
    rw [← map_mul]
    apply scalar_eq.mpr
    rw [← sub_one_mul,pow_succ,mul_comm (x^n-1)]
    exact mul_dvd_mul_left _ h₁
  have hv : f v * f v = 0 := by
    rw [← map_mul]
    apply scalar_zero.mpr
    have hdiv : π^k ∣ v := dvd_mul_right _ _
    exact (pow_dvd_pow π (show k+e+1 ≤ k+k by omega)).trans
      (by rw [pow_add]; exact mul_dvd_mul hdiv hdiv)
  have hn : (n:R)*v = π^(k+e)*b := by
    unfold v
    rw [pow_add,← hq]
    ring
  have he : (1+f v)^n = 1 + f (π^(k+e)) * f b := by
    rw [square_zero_pow hv,← map_natCast f,← map_mul,hn,map_mul]
  apply scalar_eq.mp
  change f y = f (x * (1+v)) ^ n
  rw [map_mul,map_add,map_one,mul_pow,he,← map_pow,mul_add,mul_one,← mul_assoc,hkill,
    ← map_mul,← map_add,← hb,add_sub_cancel]

theorem scalar_root [IsAdicComplete (principalAdicIdeal π) R] (hq : (n:R)*q = π^e)
    (ht : e < t) (hy : π^(t+e) ∣ y-1) :
    ∃ x : R, π^t ∣ x-1 ∧ x^n = y := by
  classical
  have step : ∀ (m : ℕ) (x : R), ∃ z, π^(t+m) ∣ z-x ∧
      (π^t ∣ x-1 → π^(t+m+e) ∣ y-x^n → π^(t+(m+1)+e) ∣ y-z^n) := by
    intro m x
    by_cases h : π^t ∣ x-1 ∧ π^(t+m+e) ∣ y-x^n
    · have hx := dvd_trans (dvd_pow_self π (show t ≠ 0 by omega)) h.1
      obtain ⟨z,hz,he⟩ := scalar_root_step hq (show e < t+m by omega) hx h.2
      exact ⟨z,hz,fun _ _ => by rwa [show t+(m+1)+e = t+m+e+1 by omega]⟩
    · exact ⟨x,by rw [sub_self]; exact dvd_zero _,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose f hf using step
  let u : ℕ → R := Nat.rec 1 f
  have close (i j : ℕ) (hij : i ≤ j) : π^(t+i) ∣ u j - u i := by
    induction j, hij using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ j hj ih =>
      have h := (pow_dvd_pow π (Nat.add_le_add_left hj t)).trans (hf j (u j)).1
      have he := dvd_add h ih
      rwa [sub_add_sub_cancel] at he
  have h₀ (i : ℕ) : π^t ∣ u i - 1 := close 0 i (Nat.zero_le _)
  have good (i : ℕ) : π^(t+i+e) ∣ y-(u i)^n := by
    induction i with
    | zero => change π^(t+0+e) ∣ y-(1:R)^n; rwa [Nat.add_zero,one_pow]
    | succ i ih => exact (hf i (u i)).2 (h₀ i) ih
  obtain ⟨x,hx⟩ := principal_complete (π := π) (fun i => principalAdicMk π i (u i))
    (fun {i j} hij => (scalar_eq.mpr ((pow_dvd_pow π (Nat.le_add_left i t)).trans
      (close i j hij))))
  refine ⟨x,scalar_eq.mp ((hx t).trans (scalar_eq.mpr (h₀ t))),?_⟩
  apply principal_ext (π := π)
  intro i
  rw [map_pow,hx,← map_pow]
  exact (scalar_eq.mpr ((pow_dvd_pow π (show i ≤ t+i+e by omega)).trans (good i))).symm

#print axioms scalar_root
end NewProof.Local.Inertia
