module

public import Mathlib.NumberTheory.FunctionField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section


/-!
# Admissible sets of primes, §§1.3, 2, 5

The primes are intrinsic. In particular no prime of a function field
over the point at infinity of a rational model is discarded. A representation
may take values in any group, including the automorphism group of a finite
module. Continuity and the order of the module play no role in these facts.
-/
noncomputable section
namespace GlobalProof
open IsLocalRing

abbrev FinPrime (K : Type) [Field K] := {v : ValuationSubring K // v ≠ ⊤}

abbrev Prime (K : Type) [Field K] := FinPrime K ⊕ NumberField.InfinitePlace K

variable {K : Type} [Field K]

def residueChar (v : FinPrime K) : ℕ :=
  ringChar (ResidueField v.val)

/-- The finite primes whose residue fields have characteristic p, and all
infinite primes. This definition makes sense in both cases. -/
def required (K : Type) [Field K] (p : ℕ) : Set (Prime K)
  | .inl v => residueChar v = p
  | .inr _ => True

theorem residueChar_eq (h : ringChar K ≠ 0) (v : FinPrime K) :
    residueChar v = ringChar K := by
  have hp := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h
  let : CharP v.val (ringChar K) := v.val.subtype.charP v.val.subtype_injective _
  apply CharP.ringChar_of_prime_eq_zero hp
  rw [← map_natCast (residue v.val), CharP.cast_eq_zero, map_zero]

theorem no_infinite_prime (h : ringChar K ≠ 0) (w : NumberField.InfinitePlace K) :
    False := by
  apply (Nat.cast_ne_zero (R := ℂ)).mpr h
  rw [← map_natCast w.embedding, ringChar.Nat.cast_ringChar, map_zero]

theorem required_empty {p : ℕ} (h : ringChar K ≠ 0) (hne : ringChar K ≠ p) :
    required K p = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro (v|w)
  · change residueChar v ≠ p
    exact (residueChar_eq h v).symm ▸ hne
  · exact (no_infinite_prime h w).elim

/-- Every finite prime has a prolongation, also for imperfect fields. -/
theorem exists_prolongation (v : FinPrime K) :
    ∃ w : ValuationSubring (AlgebraicClosure K),
      w.comap (algebraMap K (AlgebraicClosure K)) = v.val := by
  let i := algebraMap K (AlgebraicClosure K)
  let f := i.comp v.val.subtype
  obtain ⟨w, hw, loc⟩ := IsLocalRing.exists_factor_valuationRing f
  let j := f.codRestrict w.toSubring hw
  let _ : IsLocalHom j := loc
  refine ⟨w, le_antisymm ?_ (fun x hx => hw ⟨x,hx⟩)⟩
  intro x hx
  by_contra h
  have h0 : x ≠ 0 := by rintro rfl; exact h (zero_mem _)
  let z : v.val := ⟨x⁻¹, (v.val.mem_or_inv_mem x).resolve_left h⟩
  have hu : IsUnit z := by
    apply IsUnit.of_map j
    let c : w.toSubring := ⟨i x,hx⟩
    have e : j z * c = 1 := by
      apply Subtype.ext
      change i x⁻¹ * i x = 1
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    exact ⟨⟨j z,c,e,(mul_comm c (j z)).trans e⟩,rfl⟩
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have e : x⁻¹ * y.val = 1 := by
    change v.val.subtype z * v.val.subtype y = 1
    rw [← map_mul, hy, map_one]
  have eq : y.val = x := mul_left_cancel₀ (inv_ne_zero h0) (e.trans (inv_mul_cancel₀ h0).symm)
  exact h (eq ▸ y.property)

variable {H : Type} [Group H]

/-- Triviality on the inertia group at each prolongation. -/
def Unramified (ρ : Field.absoluteGaloisGroup K →* H) (v : FinPrime K) : Prop :=
  ∀ w : ValuationSubring (AlgebraicClosure K),
    w.comap (algebraMap K (AlgebraicClosure K)) = v.val →
      ∀ g : w.decompositionSubgroup K, g ∈ w.inertiaSubgroup K → ρ g.val = 1

def Admissible (p : ℕ) (ρ : Field.absoluteGaloisGroup K →* H)
    (S : Finset (Prime K)) : Prop :=
  S.Nonempty ∧ required K p ⊆ (S : Set (Prime K)) ∧
    ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified ρ v

variable {p : ℕ} {ρ : Field.absoluteGaloisGroup K →* H} {S S' : Finset (Prime K)}

theorem Admissible.enlarge (h : Admissible p ρ S) (hSS' : S ⊆ S') :
    Admissible p ρ S' :=
  ⟨h.1.mono hSS', fun _ hm => hSS' (h.2.1 hm),
    fun v hv => h.2.2 v (fun hs => hv (hSS' hs))⟩

theorem admissible_iff (h : ringChar K ≠ 0) (hne : ringChar K ≠ p) :
    Admissible p ρ S ↔ S.Nonempty ∧
      ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified ρ v := by
  rw [Admissible, required_empty h hne]
  simp only [Set.empty_subset, true_and]

theorem positive_char (F K : Type) [Field F] [Finite F] [Field K]
    [Algebra (RatFunc F) K] : ringChar K ≠ 0 := by
  have f : F →+* K := (algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))
  let : CharP K (ringChar F) := charP_of_injective_ringHom (f := f) f.injective _
  rw [ringChar.eq K (ringChar F)]
  exact (CharP.prime_ringChar F).ne_zero

/-- Applies to every global function field over the finite field F.
Even finiteness over F(t) is unnecessary for the characteristic calculation. -/
theorem admissible_over_finite_constants (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] (hne : ringChar K ≠ p) :
    Admissible p ρ S ↔ S.Nonempty ∧
      ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified ρ v := by
  exact admissible_iff (positive_char F K) hne
#print axioms positive_char
#print axioms exists_prolongation
#print axioms residueChar_eq
#print axioms no_infinite_prime
#print axioms required_empty
#print axioms Admissible.enlarge
#print axioms admissible_iff
#print axioms admissible_over_finite_constants
end GlobalProof
end
