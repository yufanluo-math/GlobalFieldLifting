module

public import Unconditional.GlobalDual

@[expose] public section


/-!
# Translation along a long cycle

When n divides the order of a translation, every n-torsion constant
function is a difference along the translation. We choose origins in
the individual orbits, with no choice of a generator of a local group.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer NewProof.Selmer.Standard
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {U : Type} [Group U] [Finite U]

def orbit (g x : U) := Set.range (fun i : ℕ => x*g^i)

theorem shift_orbit (g x : U) : orbit g (x*g) = orbit g x := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact ⟨i+1,by dsimp only; rw [pow_succ',mul_assoc]⟩
  · rintro _ ⟨i,rfl⟩
    rcases i with _|i
    · refine ⟨orderOf g - 1,?_⟩
      dsimp only
      rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one,pow_zero]
    · exact ⟨i,by dsimp only; rw [pow_succ',mul_assoc]⟩

theorem orbit_time (g : U) :
    ∃ t : U → ℕ, ∀ x, t x ≡ t (x*g)+1 [MOD orderOf g] := by
  have pick (s : Set U) : ∃ a, s.Nonempty → a ∈ s := by
    by_cases h : s.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨1,fun h' => (h h').elim⟩
  choose p hp using pick
  have e (x : U) : ∃ n : ℕ, x*g^n = p (orbit g x) := hp (orbit g x) ⟨_,0,rfl⟩
  choose t ht using e
  refine ⟨t,fun x => pow_eq_pow_iff_modEq.mp ?_⟩
  apply mul_left_cancel (a := x)
  rw [pow_succ',← mul_assoc,ht,ht,shift_orbit]

theorem orbit_diff {n : ℕ} (g : U) (h : n ∣ orderOf g) :
    ∃ t : U → ℕ, ∀ (M : Type) [AddCommGroup M] (a : M), n • a = 0 →
      ∀ x, -(t (x*g) • a) - (-(t x • a)) = a := by
  obtain ⟨t,ht⟩ := orbit_time g
  refine ⟨t,?_⟩
  intro M _ a ha x
  have he : t x • a = (t (x*g)+1) • a :=
    nsmul_eq_nsmul_iff_modEq.mpr ((ht x).of_dvd
      ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha).trans h))
  rw [he,add_smul,one_smul]
  abel

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (ε : G →* ℤ_[p]ˣ)

theorem long_digit (g : G) (inf : ∀ n : ℕ, 0 < n → ε g ^ n ≠ 1) (j : ℕ) :
    ∃ m : ℕ, p^j ∣ orderOf (digits m ε g) := by
  have hp := (Fact.out : p.Prime)
  have pos : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  let N := (p-1)*p^j
  have witness : ∃ m : ℕ, (digits (m+1) ε g)^N ≠ 1 := by
    by_contra! bad
    apply inf N (Nat.mul_pos pos (pow_pos hp.pos _))
    apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    cases m with
    | zero =>
      haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ m =>
      rw [Units.val_pow_eq_pow_val,map_pow,Units.val_one,map_one]
      exact congrArg Units.val (bad m)
  obtain ⟨m,hm⟩ := witness
  let d := digits (m+1) ε g
  have eq : d^((p-1)*p^m) = 1 := by
    have hc := orderOf_dvd_natCard d
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ hp,
      mul_comm] at hc
    exact orderOf_dvd_iff_pow_eq_one.mp hc
  rw [pow_mul] at eq
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_iff_pow_eq_one.mpr eq)
  have hj : j ≤ k := by
    by_contra! h
    apply hm
    change d^((p-1)*p^j) = 1
    rw [pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ pow_dvd_pow p h.le)
  refine ⟨m+1,(pow_dvd_pow p hj).trans ?_⟩
  rw [← hk]
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← pow_mul,mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]

#print axioms long_digit
end GlobalProof.FF.GlobalLong
end
