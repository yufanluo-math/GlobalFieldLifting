module

public import GlobalProof.FFArithmetic
public import GlobalProof.Curve
public import NewProof.LocalCyclotomic

@[expose] public section


/-!
# Selmer laws at the primes of the complete curve

The actual decomposition subgroups have already been proved compact.
They retain the original inertia subgroup and the homomorphism to the
absolute Galois group. The character is the action on p-power roots.
No prime is omitted from the index set, even over infinity on a rational
function field.
-/
noncomputable section
namespace GlobalProof.FF.Frame
open NewProof NewProof.Selmer
set_option maxRecDepth 8500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 88000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (M : Frame K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include M in
theorem ffInertia (hI : ∀ v : FinPrime K, ∀ x ∈ I (base v), ε x.val = 1) :
    FFInertia (places K) ε where
  compact v := decomposition_compact K (base v).w
  normal v := I_normal (base v)
  frobenius v := ⟨M.φ (base v), M.degree (base v)⟩
  continuous := cyclotomicCharacter.continuous p K (AlgebraicClosure K)
  unramified v := fun x hx => hI v x hx

variable {R : Type} [CommRing R] {S₀ : Finset (FinPrime K)}

include M in
theorem ffLaws (hI : ∀ v : FinPrime K, ∀ x ∈ I (base v), ε x.val = 1)
    (ar : ∃ inv, FFTheorems (places K) ε R inv)
    (hne : S₀.Nonempty) (π : R) :
    Nonempty (Standard.Laws (places K) S₀ ε π) :=
  FFArithmetic.laws ⟨M.ffInertia hI, ar⟩ hne π

#print axioms ffInertia
#print axioms ffLaws
#check ffLaws
end GlobalProof.FF.Frame
end
