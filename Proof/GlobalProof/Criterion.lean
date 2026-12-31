module

public import GlobalProof.Pair

@[expose] public section

/-!
# The two cases of §2 and the simultaneous descent of V and its dual
-/

noncomputable section
namespace GlobalProof
open IsLocalRing
variable {K H : Type} [Field K] [Group H] {p : ℕ}
  {S : Finset (Prime K)} {ρ : Field.absoluteGaloisGroup K →* H}

/-- At a prime of a number field this is the condition that p belongs
to the maximal ideal of the corresponding valuation ring. -/
theorem above_iff (hp : p.Prime) (v : FinPrime K) :
    residueChar v = p ↔ (p : v.val) ∈ maximalIdeal v.val := by
  rw [← residue_eq_zero_iff, map_natCast]
  constructor
  · intro h
    rw [← h]
    exact ringChar.Nat.cast_ringChar
  exact CharP.ringChar_of_prime_eq_zero hp

theorem number_condition (hp : p.Prime) :
    Admissible p ρ S ↔ S.Nonempty ∧
      (∀ w : NumberField.InfinitePlace K, Sum.inr w ∈ S) ∧
      (∀ v : FinPrime K, (p : v.val) ∈ maximalIdeal v.val → Sum.inl v ∈ S) ∧
      ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified ρ v := by
  constructor
  · rintro ⟨hn,hp',hu⟩
    refine ⟨hn,fun w => hp' (show Sum.inr w ∈ required K p from trivial),?_,hu⟩
    exact fun v hv => hp' (show Sum.inl v ∈ required K p from (above_iff hp v).mpr hv)
  · rintro ⟨hn,hi,hf,hu⟩
    refine ⟨hn,?_,hu⟩
    rintro (v|w) hv
    · exact hf v ((above_iff hp v).mp hv)
    · exact hi w

theorem prime_outside (hs : Admissible p ρ S) (u : Prime K) (hu : u ∉ S) :
    ∃ v : FinPrime K, u = Sum.inl v ∧ residueChar v ≠ p ∧ Unramified ρ v := by
  rcases u with v|w
  · exact ⟨v,rfl,fun h => hu (hs.2.1 (show Sum.inl v ∈ required K p from h)),hs.2.2 v hu⟩
  · exact (hu (hs.2.1 (show Sum.inr w ∈ required K p from trivial))).elim

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]

include F in
theorem one_prime (hne : ringChar K ≠ p) (hu : ∀ v, Unramified ρ v)
    (v : FinPrime K) : Admissible p ρ {Sum.inl v} :=
  (admissible_over_finite_constants F hne).mpr
    ⟨Finset.singleton_nonempty _, fun u _ => hu u⟩

variable {V : Type} [AddCommGroup V]
  {r : Gal(AlgebraicClosure K/K) →* Multiplicative (AddAut V)}

include F in
/-- The only support conditions in cross characteristic are nonemptiness,
finiteness (built into Finset) and unramifiedness at all omitted primes.
For V killed by p^a, D is the actual Cartier dual action. -/
theorem function_field_pair (hne : ringChar K ≠ p) (hp : p.Prime)
    (hc : IsLocallyConstant r) (a : ℕ) (hn : S.Nonempty)
    (hu : ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified r v) :
    ∃ (A : Restricted S →* Multiplicative (AddAut V))
      (D : Restricted S →* Multiplicative
        (AddAut (V →+ Additive (rootsOfUnity (p^a) (AlgebraicClosure K))))),
      IsLocallyConstant A ∧ IsLocallyConstant D ∧
      A.comp ((family K).proj S) = r ∧
      D.comp ((family K).proj S) = cartier r (p^a) := by
  have hs : Admissible p r S :=
    (admissible_over_finite_constants F hne).mpr ⟨hn,hu⟩
  exact hs.pair hp hc a

#print axioms above_iff
#print axioms number_condition
#print axioms prime_outside
#print axioms one_prime
#print axioms function_field_pair
#check function_field_pair
end GlobalProof
end
