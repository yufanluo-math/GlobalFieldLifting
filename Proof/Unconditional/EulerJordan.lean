module

public import NewProof.SelmerEulerCycles

@[expose] public section


/-!
# Unipotent actions on arbitrarily long tuples

The coefficients can be killed by a prime power. A block of length at
most pᵃ then admits an action by the cyclic quotient of order pᵃ⁺ʲ.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {p a j : ℕ}

theorem strip (hp : p.Prime) {i c : ℕ} (hi : 0 < i) (lt : i < p^a)
    (dvd : p^(a+j) ∣ i*c) : p^j ∣ c := by
  induction a generalizing i with
  | zero => simp only [pow_zero] at lt; omega
  | succ a ih =>
    by_cases h : p ∣ i
    · obtain ⟨i,rfl⟩ := h
      rw [pow_succ'] at lt
      rw [Nat.succ_add,pow_succ',mul_assoc] at dvd
      exact ih (Nat.pos_of_mul_pos_left hi) (Nat.lt_of_mul_lt_mul_left lt)
        (Nat.dvd_of_mul_dvd_mul_left hp.pos dvd)
    · exact ((hp.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_left
        (dvd_trans (pow_dvd_pow _ (by omega : j ≤ a+1+j)) dvd)

theorem choose_dvd (hp : p.Prime) {i : ℕ} (hi : 0 < i) (lt : i < p^a) :
    p^j ∣ (p^(a+j)).choose i := by
  apply strip hp hi lt
  have he := Nat.choose_mul (n:=p^(a+j)) (k:=i) (s:=1) hi
  rw [Nat.choose_one_right,Nat.choose_one_right,mul_comm] at he
  rw [he]
  exact dvd_mul_right _ _

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

def shift (n : ℕ) : Module.End R (Fin n → V) where
  toFun x i := if h : i.val+1 < n then x ⟨i.val+1,h⟩ else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    split <;> simp

theorem shift_apply {n : ℕ} (x : Fin n → V) (i : Fin n) :
    shift R V n x i = if h : i.val+1 < n then x ⟨i.val+1,h⟩ else 0 := rfl

theorem shift_pow_at {n : ℕ} (x : Fin n → V) (k : ℕ) (i : Fin n)
    (hi : n ≤ i.val + k) : (shift R V n ^ k) x i = 0 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,shift_apply]
    split
    · apply ih
      dsimp
      omega
    · rfl

theorem shift_pow {n i : ℕ} (h : n ≤ i) : shift R V n ^ i = 0 :=
  LinearMap.ext fun x => funext fun k => shift_pow_at R V x i k (by omega)

def block (n : ℕ) := shift R V n + 1

theorem block_pow (hp : p.Prime) (kill : ∀ x : V, p^j • x = 0) {n : ℕ}
    (hn : n ≤ p^a) : block R V n ^ (p^(a+j)) = 1 := by
  rw [block,(Commute.one_right _).add_pow,Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    by_cases h : n ≤ i
    · rw [shift_pow R V h,zero_mul,zero_mul]
    · obtain ⟨d,hd⟩ := choose_dvd (j:=j) hp (Nat.pos_of_ne_zero hi) ((lt_of_not_ge h).trans_le hn)
      have e : ((p^j : ℕ) : Module.End R (Fin n → V)) = 0 := by
        apply LinearMap.ext
        intro x
        rw [Module.End.natCast_apply]
        exact funext fun i => kill (x i)
      rw [hd,Nat.cast_mul,e,zero_mul,mul_zero]
  · simp

#print axioms block_pow
end GlobalProof.FF.EulerGrowth
end
