module

public import GlobalProof.Frob
public import NewProof.SelmerRootSequence

@[expose] public section


/-!
# A compatible family of primitive roots in the algebraic closure
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof.Selmer.Number
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Ω" => AlgebraicClosure K

theorem rootSequence (c : Cross K p) : Nonempty (RootSequence Ω p) := by
  let : NeZero (p : K) := ⟨fun h => c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)⟩
  let : NeZero (p : Ω) := ⟨by
    rw [← map_natCast (algebraMap K Ω)]
    exact (map_ne_zero (algebraMap K Ω)).mpr (NeZero.ne (p : K))⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω p
  choose f hf using fun x : Ω => IsAlgClosed.exists_pow_nat_eq x (NeZero.pos p)
  let b (n : ℕ) := f^[n] z
  have step (n : ℕ) : b (n+1)^p = b n := by
    unfold b
    rw [Function.iterate_succ_apply',hf]
  have h (n : ℕ) : IsPrimitiveRoot (b n) (p^(n+1)) := by
    induction n with
    | zero => rw [Nat.zero_add,pow_one]; exact hz
    | succ n ih =>
      constructor
      · rw [pow_succ' p (n+1),pow_mul,step,ih.pow_eq_one]
      · intro t ht
        have d : p^(n+1) ∣ t := ih.dvd_of_pow_eq_one t (by
          rw [← step n,pow_right_comm,ht,one_pow])
        obtain ⟨k,rfl⟩ := (dvd_pow_self p (show n+1 ≠ 0 by omega)).trans d
        rw [pow_mul,step] at ht
        rw [pow_succ' p (n+1)]
        exact Nat.mul_dvd_mul_left p (ih.dvd_of_pow_eq_one k ht)
  let r : ℕ → Ω := fun n => Nat.casesOn n 1 b
  refine ⟨⟨r,?_,?_⟩⟩
  · rintro (_ | n)
    · rw [pow_zero]
      exact IsPrimitiveRoot.one
    · exact h n
  · rintro (_ | n)
    · exact hz.pow_eq_one
    · exact step n

#print axioms rootSequence
end GlobalProof.FF.Normalize
end
