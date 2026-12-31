module

public import GlobalProof.Criterion
public import Mathlib.GroupTheory.PGroup

@[expose] public section


/-!
# The unit hypothesis in Milne, Arithmetic Duality Theorems, I.4.10

In both cases the order of a finite p-primary module must be a unit
in the intersection of all valuation rings outside S.
-/
noncomputable section
namespace GlobalProof
open IsLocalRing
variable {K : Type} [Field K] {p : ℕ} {S : Finset (Prime K)}

def sIntegers (S : Finset (Prime K)) : Subring K where
  carrier := {x | ∀ v : FinPrime K, Sum.inl v ∉ S → x ∈ v.val}
  one_mem' := fun v _ => one_mem v.val
  mul_mem' := fun hx hy v hv => mul_mem (hx v hv) (hy v hv)
  zero_mem' := fun v _ => zero_mem v.val
  add_mem' := fun hx hy v hv => add_mem (hx v hv) (hy v hv)
  neg_mem' := fun hx v hv => neg_mem (hx v hv)

theorem unit_iff (hp : p.Prime) (hne : ringChar K ≠ p) :
    IsUnit (p : sIntegers S) ↔
      ∀ v : FinPrime K, Sum.inl v ∉ S → residueChar v ≠ p := by
  constructor
  · intro hu v hv
    let f : sIntegers S →+* v.val := (sIntegers S).subtype.codRestrict v.val.toSubring
      (fun x => x.property v hv)
    have hw := hu.map f
    rw [map_natCast] at hw
    exact fun he => (notMem_maximalIdeal.mpr hw) ((above_iff hp v).mp he)
  · intro hc
    have h0 : (p : K) ≠ 0 := fun h => hne (CharP.ringChar_of_prime_eq_zero hp h)
    have hmem : (p : K)⁻¹ ∈ sIntegers S := by
      intro v hv
      have hu : IsUnit (p : v.val) :=
        notMem_maximalIdeal.mp (fun h => hc v hv ((above_iff hp v).mpr h))
      obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
      have he := congrArg v.val.subtype hz
      rw [map_mul, map_natCast, map_one] at he
      rw [← eq_inv_of_mul_eq_one_right he]
      exact z.property
    refine IsUnit.of_mul_eq_one (⟨(p : K)⁻¹,hmem⟩ : sIntegers S) ?_
    apply (sIntegers S).subtype_injective
    rw [map_mul, map_natCast, map_one]
    exact mul_inv_cancel₀ h0

theorem function_field_unit (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]
    (hp : p.Prime) (hne : ringChar K ≠ p) (S : Finset (Prime K)) :
    IsUnit (p : sIntegers S) := by
  have hpos := positive_char F K
  exact (unit_iff hp hne).mpr (fun v _ he => hne ((residueChar_eq hpos v).symm.trans he))

variable {V : Type} [AddCommGroup V] [Finite V]
  {ρ : Gal(AlgebraicClosure K/K) →* Multiplicative (AddAut V)}

theorem Admissible.order_unit (hs : Admissible p ρ S)
    (hp : p.Prime) (hne : ringChar K ≠ p)
    (hV : ∀ x : V, ∃ e : ℕ, (p ^ e) • x = 0) :
    IsUnit (Nat.card V : sIntegers S) := by
  let : Fact p.Prime := ⟨hp⟩
  have h : IsPGroup p (Multiplicative V) := by
    intro x
    obtain ⟨e,he⟩ := hV x.toAdd
    exact ⟨e, congrArg Multiplicative.ofAdd he⟩
  obtain ⟨n,hn⟩ := h.exists_card_eq
  change Nat.card V = p ^ n at hn
  rw [hn, Nat.cast_pow]
  have hu : IsUnit (p : sIntegers S) := (unit_iff hp hne).mpr
    (fun v hv he => hv (hs.2.1 (show Sum.inl v ∈ required K p from he)))
  exact hu.pow n

theorem Admissible.milne_inputs (hs : Admissible p ρ S)
    (hp : p.Prime) (hne : ringChar K ≠ p) (hc : IsLocallyConstant ρ)
    (a : ℕ) (hV : ∀ x : V, (p ^ a) • x = 0) :
    IsUnit (Nat.card V : sIntegers S) ∧
    ∃ (A : Restricted S →* Multiplicative (AddAut V))
      (D : Restricted S →* Multiplicative
        (AddAut (V →+ Additive (rootsOfUnity (p^a) (AlgebraicClosure K))))),
      IsLocallyConstant A ∧ IsLocallyConstant D ∧
      A.comp ((family K).proj S) = ρ ∧
      D.comp ((family K).proj S) = cartier ρ (p^a) :=
  ⟨hs.order_unit hp hne (fun x => ⟨a,hV x⟩), hs.pair hp hc a⟩

#print axioms Admissible.milne_inputs
#print axioms unit_iff
#print axioms function_field_unit
#print axioms Admissible.order_unit
end GlobalProof
end
