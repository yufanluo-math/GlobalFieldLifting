module

public import NewProof.LocalFrames

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ}

def placeNorm : Place K → ℕ
  | .inl v => Nat.card (𝓞 K ⧸ v.asIdeal)
  | .inr _ => 1

theorem norm_coprime [Fact p.Prime] (v : FinPlace K) (hv : ¬ Above p v) :
    p.Coprime (placeNorm (.inl v)) := by
  let k := 𝓞 K ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field v.asIdeal
  let : Fintype k := Fintype.ofFinite _
  obtain ⟨n,hq,h⟩ := FiniteField.card k (ringChar k)
  have hne : p ≠ ringChar k := by
    intro he
    apply hv
    rw [Above, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, he]
    exact ringChar.Nat.cast_ringChar
  change p.Coprime (Nat.card k)
  rw [Nat.card_eq_fintype_card,h]
  exact (Nat.coprime_primes (Fact.out : p.Prime) hq |>.mpr hne).pow_right _

def ContainsRequired (p : ℕ) (S : Finset (Place K)) : Prop :=
  (∀ v : FinPlace K, Above p v → Sum.inl v ∈ S) ∧ ∀ w : InfinitePlace K, Sum.inr w ∈ S

end NewProof.Local
