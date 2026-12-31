module

public import GlobalProof.Admissibility
public import GlobalProof.CGValuationAevalSubCoeffZeroLe

@[expose] public section


/-!
# All primes on a function field

The input is a finite extension of F(t) with F finite. Neither
separability over F(t) nor relative algebraic closure of F is assumed.
-/
noncomputable section
namespace GlobalProof
open GroundTheory.FunctionField IsLocalRing

variable (F : Type) [Field F] [Finite F] {K : Type} [Field K]

def intrinsicPrime [Algebra F K] (v : FinPrime K) : Place F K where
  ring := v.val
  ne_top := v.property
  algebraMap_mem c := by
    by_cases hc : c = 0
    · rw [hc,map_zero]; exact zero_mem _
    let : Fintype F := Fintype.ofFinite F
    have hn : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
    apply (v.val.valuation_le_one_iff _).mp
    apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ v.val.valuation (algebraMap F K c)) hn).mp
    rw [← map_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one, map_one]

omit [Finite F] in
theorem functionField_model [Algebra (RatFunc F) K] [FunctionField F K]
    [Algebra F K] [IsScalarTower F (RatFunc F) K] :
    IsFunctionField F K := by
  refine ⟨algebraMap (RatFunc F) K RatFunc.X, ?_, ?_⟩
  · exact (transcendental_algebraMap_iff (algebraMap (RatFunc F) K).injective).mpr RatFunc.transcendental_X
  · exact FunctionField.FiniteDimensional.adjoin_algebraMap_X

theorem finite_residue [Algebra (RatFunc F) K] [FunctionField F K] (v : FinPrime K) :
    Finite (ResidueField v.val) := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  let : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField F K := functionField_model F
  exact (show Finite (intrinsicPrime F v).ResidueField from Module.finite_of_finite F)

theorem dvr_prime [Algebra (RatFunc F) K] [FunctionField F K] (v : FinPrime K) :
    IsDiscreteValuationRing v.val := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  let : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField F K := functionField_model F
  exact inferInstanceAs (IsDiscreteValuationRing (intrinsicPrime F v).ring)

omit [Finite F] in
theorem nonempty_prime [Algebra (RatFunc F) K] [FunctionField F K] :
    Nonempty (FinPrime K) := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  let : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField F K := functionField_model F
  obtain ⟨v⟩ := Place.nonempty (k := F) (K := K)
  exact ⟨v.ring,v.ne_top⟩

theorem finite_poles [Algebra (RatFunc F) K] [FunctionField F K] (x : K) :
    {v : FinPrime K | x ∉ v.val}.Finite := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  let : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField F K := functionField_model F
  have hj : Function.Injective (intrinsicPrime F (K:=K)) :=
    fun _ _ h => Subtype.ext (congrArg (fun a : Place F K => a.ring) h)
  have hs : {v : Place F K | v.ord x ≠ 0}.Finite := Place.finite_ord_ne_zero x
  refine (hs.preimage hj.injOn).subset ?_
  intro v hx
  change x ∉ v.val at hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_mem _)
  change (intrinsicPrime F v).ord x ≠ 0
  intro he
  exact hx (((intrinsicPrime F v).ord_nonneg_iff hx0).mp (le_of_eq he.symm))

#print axioms dvr_prime
#print axioms nonempty_prime
#print axioms finite_poles
#print axioms intrinsicPrime
#print axioms functionField_model
#print axioms finite_residue
end GlobalProof
end
