module

public import NewProof.LocalTameDense

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Two generators for the intersection of a tame group with an
open subgroup. Work first in the abstract quotient by P. Choose the
least positive inertia period and the least positive Frobenius
exponent realized after some translation by inertia. -/
noncomputable section
namespace NewProof.Local.TameWords

variable {G : Type} [Group G] {F T : G} {L : Subgroup G} {q a d : ℕ} {b : ℤ}

theorem inertia_period {r : ℕ} (hr : 0 < r) (ht : T^r ∈ L) :
    ∃ d : ℕ, 0 < d ∧ d ∣ r ∧ T^d ∈ L ∧
      ∀ z : ℤ, T^z ∈ L → ∃ k : ℤ, T^z = (T^d)^k := by
  classical
  have h : ∃ d : ℕ, 0 < d ∧ T^d ∈ L := ⟨r,hr,ht⟩
  let d := Nat.find h
  obtain ⟨hd,hm⟩ := Nat.find_spec h
  have hdvd (n : ℕ) (hn : T^n ∈ L) : d ∣ n := by
    have hz : T^(n%d) ∈ L := by
      rw [← L.mul_mem_cancel_right (L.pow_mem hm (n/d)),← pow_mul,← pow_add]
      rwa [Nat.mod_add_div]
    apply Nat.dvd_of_mod_eq_zero
    by_contra! he
    exact Nat.find_min h (Nat.mod_lt n hd) ⟨Nat.pos_of_ne_zero he,hz⟩
  refine ⟨d,hd,hdvd r ht,hm,?_⟩
  intro z hz
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast] at hz ⊢
    obtain ⟨j,rfl⟩ := hdvd n hz
    exact ⟨j,by rw [zpow_natCast,pow_mul]⟩
  · rw [zpow_neg,zpow_natCast,L.inv_mem_iff] at hz
    obtain ⟨j,rfl⟩ := hdvd n hz
    exact ⟨-(j:ℤ),by rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,pow_mul]⟩

theorem shifted_pow (rel : F*T*F⁻¹ = T^q) (a : ℕ) (b : ℤ) (k : ℕ) :
    ∃ z : ℤ, (T^b*F^a)^k = T^z * F^(a*k) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + (q^(a*k):ℕ)*b,?_⟩
    rw [pow_succ,hz,←mul_assoc,mul_assoc _ (F^(a*k)),move_int rel,
      zpow_add,Nat.mul_succ,pow_add]
    simp only [mul_assoc]

theorem divide_word (rel : F*T*F⁻¹ = T^q) (a : ℕ) (b : ℤ) (m n : ℕ) :
    ∃ z : ℤ, T^m * F^n = T^z * F^(n%a) * (T^b*F^a)^(n/a) := by
  obtain ⟨j,hj⟩ := shifted_pow rel a b (n/a)
  refine ⟨(m:ℤ) - (q^(n%a):ℕ)*j,?_⟩
  rw [hj,←mul_assoc,mul_assoc _ (F^(n%a)),move_int rel,←mul_assoc,
    ← zpow_add,sub_add_cancel,zpow_natCast,mul_assoc,← pow_add,Nat.mod_add_div]

theorem frobenius_period (rel : F*T*F⁻¹ = T^q) {r : ℕ} (hr : 0 < r) (hf : F^r ∈ L) :
    ∃ (a : ℕ) (b : ℤ), 0 < a ∧ T^b*F^a ∈ L ∧
      ∀ m n : ℕ, T^m * F^n ∈ L → ∃ z : ℤ, T^z ∈ L ∧
        T^m * F^n = T^z * (T^b*F^a)^(n/a) := by
  classical
  have h : ∃ a : ℕ, 0 < a ∧ ∃ b : ℤ, T^b * F^a ∈ L := ⟨r,hr,0,by simpa using hf⟩
  let a := Nat.find h
  obtain ⟨ha,b,hb⟩ := Nat.find_spec h
  refine ⟨a,b,ha,hb,?_⟩
  intro m n hm
  obtain ⟨z,hz⟩ := divide_word rel a b m n
  have hz' := (L.mul_mem_cancel_right (L.pow_mem hb (n/a))).mp (hz ▸ hm)
  have he : n % a = 0 := by
    by_contra! he
    exact Nat.find_min h (Nat.mod_lt n ha) ⟨Nat.pos_of_ne_zero he,z,hz'⟩
  rw [he,pow_zero,mul_one] at hz hz'
  exact ⟨z,hz',hz⟩

end NewProof.Local.TameWords
